module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic

/-!
# Hyperplane Covers, Essential Covers, Alon–Füredi Non-Covering, and Saxton's Conjecture

This module formalizes hyperplane covers and essential covers of the Boolean hypercube
$\{0, 1\}^\iota$, the Alon–Füredi non-covering theorem on $\{0, 1\}^\iota \setminus \{x_0\}$, the
Linial–Radhakrishnan row-support bound $|\mathrm{supp}(v_i)| \le 2k - 2$ and $\Omega(\sqrt{n})$
lower bound on essential covers, and Saxton's permanent conjecture:

1. **Boolean cube vertices and cover predicates**: `PaperLib.BooleanCube.vertex`,
   `PaperLib.BooleanCube.IsBoolVec`, `PaperLib.BooleanCube.rowSupport`,
   `PaperLib.BooleanCube.IsHyperplaneCover`, `PaperLib.BooleanCube.IsEssentialCover`, and the
   matrix-level predicate `PaperLib.Matrix.IsEssential`, together with `Equiv` relabeling
   invariance, row-nonemptiness/subsingleton edge APIs, positive and negative witnesses on `Fin 2`,
   and the even-dimensional Linial–Radhakrishnan $\lceil n/2 \rceil + 1$ construction.
2. **Alon–Füredi Cube Non-Covering Theorem**:
   `PaperLib.BooleanCube.card_le_of_cover_sdiff_singleton`, proving via multilinear polynomial
   reduction over $\mathbb{R}[X_j : j \in \iota]$ that any family of hyperplanes covering
   $\{0, 1\}^\iota \setminus \{x_0\}$ and missing $x_0$ has size at least $|\iota|$, paired with
   the tight coordinate-hyperplane witness.
3. **Linial–Radhakrishnan support and cover-size bounds**:
   `PaperLib.BooleanCube.card_rowSupport_le_two_mul_sub_two`
   ($|\mathrm{supp}(v_i)| \le 2|\kappa| - 2$),
   `PaperLib.BooleanCube.card_rowSupport_le_two_mul`, and the quadratic bound
   `PaperLib.BooleanCube.card_le_two_mul_sq_of_isEssentialCover` ($|\iota| \le 2|\kappa|^2$), plus
   matrix wrappers.
4. **Saxton's Permanent Conjecture**: the Hall-type row-union condition
   `PaperLib.Matrix.HasSaxtonSupportCondition`, the open conjecture
   `PaperLib.Matrix.SaxtonPermanentConjectureAt` and `PaperLib.Matrix.SaxtonPermanentConjecture`
   (formalized strictly as (under standard Lean axioms) `Prop` predicates), arbitrary-`Fintype`
   equivalence, unconditional $m \in \{0, 1\}$ base cases, and a $2 \times 2$ sharpness
   counterexample satisfying Hall's condition $|N(J)| \ge |J|$ while failing $2|J| - 1$ with
   vanishing permanent.

## Main declarations

- `PaperLib.BooleanCube.vertex`, `PaperLib.BooleanCube.IsBoolVec`,
  `PaperLib.BooleanCube.rowSupport`: Boolean cube vertex embedding
  $(\iota \to \mathrm{Bool}) \to (\iota \to \mathbb{R})$ and row support.
- `PaperLib.BooleanCube.IsHyperplaneCover`, `PaperLib.BooleanCube.IsEssentialCover`,
  `PaperLib.Matrix.IsEssential`: hyperplane cover and essential cover predicates with `(E1)`–`(E3)`.
- `PaperLib.BooleanCube.isEssentialCover_linialRadhakrishnan`: Linial–Radhakrishnan
  $(m + 1)$-hyperplane essential cover of $\{0, 1\}^{2m}$.
- `PaperLib.BooleanCube.card_le_of_cover_sdiff_singleton`: Alon–Füredi cube non-covering theorem.
- `PaperLib.BooleanCube.card_rowSupport_le_two_mul_sub_two`,
  `PaperLib.BooleanCube.card_le_two_mul_mul_sub_one_of_isEssentialCover`,
  `PaperLib.BooleanCube.card_le_two_mul_sq_of_isEssentialCover`: Linial–Radhakrishnan support bound
  and $\Omega(\sqrt{n})$ essential-cover lower bound.
- `PaperLib.Matrix.HasSaxtonSupportCondition`, `PaperLib.Matrix.SaxtonPermanentConjectureAt`,
  `PaperLib.Matrix.SaxtonPermanentConjecture`: Saxton's permanent conjecture and unconditional base
  cases and sharpness witnesses.

## References

* Alexander Barvinok, *Smoothed counting of 0-1 points in polyhedra*, arXiv:2103.05488 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.BooleanCube

/-! ### Boolean Cube Vertices, Supports, and Cover Predicates -/

section Vertices

variable {ι : Type*}

/-- Canonical vertex embedding $\{0, 1\}^\iota \hookrightarrow \mathbb{R}^\iota$ sending `true`
to `1` and `false` to `0`. -/
@[expose]
def vertex (x : ι → Bool) : ι → ℝ :=
  fun j ↦ if x j then 1 else 0

/-- Definitional unfolding of `PaperLib.BooleanCube.vertex`. -/
lemma vertex_def (x : ι → Bool) :
    vertex x = fun j ↦ if x j then 1 else 0 := rfl

/-- Coordinatewise evaluation of `PaperLib.BooleanCube.vertex`. -/
@[simp, grind =]
lemma vertex_apply (x : ι → Bool) (j : ι) :
    vertex x j = if x j then 1 else 0 := rfl

/-- The all-`false` configuration maps to the zero vector under `PaperLib.BooleanCube.vertex`. -/
@[simp]
lemma vertex_false : vertex (fun _ : ι ↦ false) = 0 := by
  ext j; simp

/-- The all-`true` configuration maps to the all-ones vector under
`PaperLib.BooleanCube.vertex`. -/
@[simp]
lemma vertex_true : vertex (fun _ : ι ↦ true) = 1 := by
  ext j; simp

/-- `PaperLib.BooleanCube.vertex` is injective. -/
lemma vertex_injective : Function.Injective (vertex (ι := ι)) := by
  intro x y hxy
  ext j
  have hj := congr_fun hxy j
  cases hx : x j <;> cases hy : y j <;> simp_all

/-- Idempotence of $\{0, 1\}$-valued coordinates: $(x_j)^2 = x_j$. -/
lemma vertex_sq (x : ι → Bool) (j : ι) : vertex x j ^ 2 = vertex x j := by
  cases hx : x j <;> simp [hx]

/-- Positive natural powers of $\{0, 1\}$-valued coordinates equal themselves. -/
lemma vertex_pow_eq_vertex (x : ι → Bool) (j : ι) {e : ℕ} (he : e ≠ 0) :
    vertex x j ^ e = vertex x j := by
  cases hx : x j <;> simp [hx, he]

/-- Every coordinate of `PaperLib.BooleanCube.vertex x` is nonnegative. -/
lemma vertex_nonneg (x : ι → Bool) (j : ι) : 0 ≤ vertex x j := by
  cases hx : x j <;> simp [hx]

/-- Every coordinate of `PaperLib.BooleanCube.vertex x` is at most `1`. -/
lemma vertex_le_one (x : ι → Bool) (j : ι) : vertex x j ≤ 1 := by
  cases hx : x j <;> simp [hx]

/-- Every coordinate of `PaperLib.BooleanCube.vertex x` lies in `{0, 1}`. -/
lemma vertex_eq_zero_or_one (x : ι → Bool) (j : ι) : vertex x j = 0 ∨ vertex x j = 1 := by
  cases hx : x j <;> simp [hx]

/-- Coordinatewise XOR flip: `vertex (fun j ↦ bne (x j) (x₀ j)) j` equals `1 - vertex x j` when
`x₀ j = true` and `vertex x j` when `x₀ j = false`. -/
lemma vertex_bne (x x₀ : ι → Bool) (j : ι) :
    vertex (fun k ↦ bne (x k) (x₀ k)) j = if x₀ j then 1 - vertex x j else vertex x j := by
  cases hx : x j <;> cases hx0 : x₀ j <;> simp [hx, hx0]

/-- Predicate characterizing real vectors belonging to the Boolean cube $\{0, 1\}^\iota$. -/
@[expose]
def IsBoolVec (x : ι → ℝ) : Prop :=
  ∀ j : ι, x j = 0 ∨ x j = 1

/-- Definitional unfolding of `PaperLib.BooleanCube.IsBoolVec`. -/
lemma isBoolVec_def (x : ι → ℝ) :
    IsBoolVec x = (∀ j : ι, x j = 0 ∨ x j = 1) := rfl

/-- Membership characterization for `PaperLib.BooleanCube.IsBoolVec`. -/
@[grind =]
lemma isBoolVec_iff (x : ι → ℝ) :
    IsBoolVec x ↔ ∀ j : ι, x j = 0 ∨ x j = 1 := Iff.rfl

/-- Every `PaperLib.BooleanCube.vertex` satisfies `PaperLib.BooleanCube.IsBoolVec`. -/
lemma isBoolVec_vertex (x : ι → Bool) : IsBoolVec (vertex x) :=
  fun j ↦ vertex_eq_zero_or_one x j

/-- A real vector lies in $\{0, 1\}^\iota$ if and only if it is the image of some
`b : ι → Bool` under `PaperLib.BooleanCube.vertex`. -/
lemma isBoolVec_iff_exists_vertex (x : ι → ℝ) :
    IsBoolVec x ↔ ∃ b : ι → Bool, vertex b = x := by
  classical
  refine ⟨fun hx ↦ ⟨fun j ↦ decide (x j = 1), funext fun j ↦ ?_⟩, ?_⟩
  · rcases hx j with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨b, rfl⟩
    exact isBoolVec_vertex b

/-- The column support $\mathrm{supp}(v_i) = \{j \in \iota \mid v_{ij} \neq 0\}$ of row `i` in a
row-indexed family `v : κ → ι → ℝ`. -/
@[expose]
noncomputable def rowSupport {κ : Type*} [Fintype ι] (v : κ → ι → ℝ) (i : κ) : Finset ι :=
  by classical exact Finset.univ.filter (fun j ↦ v i j ≠ 0)

/-- Definitional unfolding of `PaperLib.BooleanCube.rowSupport`. -/
lemma rowSupport_def {κ : Type*} [Fintype ι] (v : κ → ι → ℝ) (i : κ) :
    rowSupport v i = by classical exact Finset.univ.filter (fun j ↦ v i j ≠ 0) := rfl

/-- Membership characterization for `PaperLib.BooleanCube.rowSupport`. -/
@[simp, grind =]
lemma mem_rowSupport_iff {κ : Type*} [Fintype ι] {v : κ → ι → ℝ} {i : κ} {j : ι} :
    j ∈ rowSupport v i ↔ v i j ≠ 0 := by
  classical simp [rowSupport_def]

end Vertices

section Covers

variable {ι κ : Type*} [Fintype ι]

/-- A family of hyperplanes $\langle v_i, x \rangle = \mu_i$ ($i \in \kappa$) forms a **hyperplane
cover** of $\{0, 1\}^\iota$ if every vertex $x \in \{0, 1\}^\iota$ satisfies at least one
equation. -/
@[expose]
def IsHyperplaneCover (v : κ → ι → ℝ) (μ : κ → ℝ) : Prop :=
  ∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i

/-- Definitional unfolding of `PaperLib.BooleanCube.IsHyperplaneCover`. -/
lemma isHyperplaneCover_def (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsHyperplaneCover v μ = (∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i) := rfl

/-- Characterization of `PaperLib.BooleanCube.IsHyperplaneCover`. -/
@[grind =]
lemma isHyperplaneCover_iff (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsHyperplaneCover v μ ↔ ∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i := Iff.rfl

/-- A family of hyperplanes $\langle v_i, x \rangle = \mu_i$ ($i \in \kappa$) forms an **essential
cover** of $\{0, 1\}^\iota$ if it covers every vertex (E1), every coordinate appears in at least
one hyperplane (E2), and no hyperplane is redundant (E3). -/
@[expose]
def IsEssentialCover (v : κ → ι → ℝ) (μ : κ → ℝ) : Prop :=
  IsHyperplaneCover v μ ∧
    (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
    (∀ i : κ, ∃ x : ι → Bool,
      v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i')

/-- Definitional unfolding of `PaperLib.BooleanCube.IsEssentialCover`. -/
lemma isEssentialCover_def (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ = (IsHyperplaneCover v μ ∧
      (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
      (∀ i : κ, ∃ x : ι → Bool,
        v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i')) := rfl

/-- Expanded characterization of `PaperLib.BooleanCube.IsEssentialCover` into (E1)–(E3). -/
lemma isEssentialCover_iff (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ ↔
      (∀ x : ι → Bool, ∃ i : κ, v i ⬝ᵥ vertex x = μ i) ∧
      (∀ j : ι, ∃ i : κ, v i j ≠ 0) ∧
      (∀ i : κ, ∃ x : ι → Bool,
        v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i') :=
  Iff.rfl

/-- Every vertex of `{0, 1}^ι` is covered by a hyperplane cover. -/
lemma IsHyperplaneCover.exists_dotProduct_eq {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsHyperplaneCover v μ) (x : ι → Bool) :
    ∃ i : κ, v i ⬝ᵥ vertex x = μ i := h x

/-- An essential cover is in particular a hyperplane cover (E1). -/
lemma IsEssentialCover.isHyperplaneCover {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) : IsHyperplaneCover v μ := h.1

/-- Every coordinate appears with a nonzero coefficient in some hyperplane of an essential cover
(E2). -/
lemma IsEssentialCover.exists_entry_ne_zero {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (j : ι) : ∃ i : κ, v i j ≠ 0 := h.2.1 j

/-- Every hyperplane in an essential cover uniquely covers at least one vertex of `{0, 1}^ι`
(E3). -/
lemma IsEssentialCover.exists_unique_vertex {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (i : κ) :
    ∃ x : ι → Bool, v i ⬝ᵥ vertex x = μ i ∧ ∀ i' : κ, i' ≠ i → v i' ⬝ᵥ vertex x ≠ μ i' :=
  h.2.2 i

/-- Any hyperplane cover of `{0, 1}^ι` has a nonempty index type `κ`. -/
lemma IsHyperplaneCover.nonempty_rows {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsHyperplaneCover v μ) : Nonempty κ :=
  let ⟨i, _⟩ := h (fun _ ↦ false)
  ⟨i⟩

/-- Any essential cover of `{0, 1}^ι` has a nonempty index type `κ`. -/
lemma IsEssentialCover.nonempty_rows {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) : Nonempty κ :=
  h.isHyperplaneCover.nonempty_rows

/-- Over an empty coordinate index `ι`, an essential cover can have at most one hyperplane. -/
lemma IsEssentialCover.subsingleton_rows_of_isEmpty [IsEmpty ι] {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) : Subsingleton κ := by
  refine ⟨fun i₁ i₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨x₁, hx₁, _⟩ := h.exists_unique_vertex i₁
  obtain ⟨x₂, _, hx₂⟩ := h.exists_unique_vertex i₂
  have hdot1 : v i₁ ⬝ᵥ vertex x₁ = 0 := by simp [dotProduct]
  have hdot2 : v i₁ ⬝ᵥ vertex x₂ = 0 := by simp [dotProduct]
  exact hx₂ i₁ hne (hdot2.trans (hdot1.symm.trans hx₁))

/-- Over an empty coordinate index `ι` and a `Unique` hyperplane index `κ`, `(v, μ)` is an
essential cover if and only if `μ default = 0`. -/
lemma isEssentialCover_of_isEmpty_of_unique [IsEmpty ι] [Unique κ] (v : κ → ι → ℝ) (μ : κ → ℝ) :
    IsEssentialCover v μ ↔ μ default = 0 := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h.isHyperplaneCover (fun _ ↦ false)
    rw [Unique.eq_default i] at hi
    simpa [dotProduct] using hi.symm
  · refine ⟨fun _ ↦ ⟨default, by simp [dotProduct, h0]⟩, fun j ↦ isEmptyElim j, fun i ↦ ?_⟩
    refine ⟨fun _ ↦ false, by simp [dotProduct, Unique.eq_default i, h0], fun i' hi' ↦ ?_⟩
    exact absurd (Subsingleton.elim i' i) hi'

/-- When `ι` is nonempty, every hyperplane in an essential cover has nonempty support. -/
lemma IsEssentialCover.rowSupport_nonempty [Nonempty ι] {v : κ → ι → ℝ} {μ : κ → ℝ}
    (h : IsEssentialCover v μ) (i : κ) : (rowSupport v i).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ j : ι, v i j = 0 := by
    intro j
    by_contra hne
    have hj : j ∈ rowSupport v i := mem_rowSupport_iff.mpr hne
    rw [hemp] at hj
    simp at hj
  have hdot_zero : ∀ x : ι → Bool, v i ⬝ᵥ vertex x = 0 :=
    fun x ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
  obtain ⟨x, hx, _⟩ := h.exists_unique_vertex i
  have hμ : μ i = 0 := hx.symm.trans (hdot_zero x)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨i', hi'j⟩ := h.exists_entry_ne_zero j₀
  have hne : i' ≠ i := fun heq ↦ hi'j (heq ▸ hzero j₀)
  obtain ⟨x', _, hx'⟩ := h.exists_unique_vertex i'
  exact hx' i hne.symm ((hdot_zero x').trans hμ.symm)

/-- Any essential cover of `{0, 1}^ι` for nonempty `ι` requires at least `2` hyperplanes. -/
lemma IsEssentialCover.two_le_card_of_nonempty [Nonempty ι] [Fintype κ] {v : κ → ι → ℝ}
    {μ : κ → ℝ} (h : IsEssentialCover v μ) : 2 ≤ Fintype.card κ := by
  obtain ⟨i⟩ := h.nonempty_rows
  obtain ⟨j₀, hj₀⟩ := h.rowSupport_nonempty i
  have hvij : v i j₀ ≠ 0 := mem_rowSupport_iff.mp hj₀
  by_contra hlt
  have hsub : Subsingleton κ :=
    Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp (not_le.mp hlt))
  let x₀ : ι → Bool := fun _ ↦ false
  let x₁ : ι → Bool := fun j ↦ by classical exact decide (j = j₀)
  obtain ⟨i₀, hi₀⟩ := h.isHyperplaneCover x₀
  obtain ⟨i₁, hi₁⟩ := h.isHyperplaneCover x₁
  rw [Subsingleton.elim i₀ i] at hi₀
  rw [Subsingleton.elim i₁ i] at hi₁
  have hdiff : v i ⬝ᵥ vertex x₁ - v i ⬝ᵥ vertex x₀ = v i j₀ := by
    classical
    simp only [dotProduct, vertex_apply]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
      (fun hj ↦ absurd (Finset.mem_univ _) hj)).trans (by simp [x₀, x₁])
    simp [x₀, x₁, hj]
  exact hvij (by linarith)

/-- Reindexing the hyperplane index `κ` via an equivalence preserves
`PaperLib.BooleanCube.IsHyperplaneCover`. -/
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
`PaperLib.BooleanCube.IsHyperplaneCover`. -/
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

/-- Reindexing the hyperplane index `κ` via an equivalence preserves
`PaperLib.BooleanCube.IsEssentialCover`. -/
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
`PaperLib.BooleanCube.IsEssentialCover`. -/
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

end Covers

/-! ### Concrete Witnesses and the Linial–Radhakrishnan Construction -/

section Witnesses

/-- Positive witness of an essential cover of `{0, 1}^2` by `2` hyperplanes (`x₀ + x₁ = 1` and
`x₀ - x₁ = 0`). -/
theorem exists_isEssentialCover_fin_two :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), IsEssentialCover v μ := by
  let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨v, μ, ?_, fun j ↦ ⟨0, by simp [v]⟩, fun i ↦ ?_⟩
  · intro x
    cases hx0 : x 0 <;> cases hx1 : x 1
    · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
    · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
    · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
    · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
  · fin_cases i
    · refine ⟨fun j ↦ if j = 0 then true else false, ?_, fun i' hi' ↦ ?_⟩
      · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
      · fin_cases i'
        · exact absurd rfl hi'
        · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
    · refine ⟨fun _ ↦ false, ?_, fun i' hi' ↦ ?_⟩
      · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
      · fin_cases i'
        · rw [dotProduct, Fin.sum_univ_two]; simp [v, μ]
        · exact absurd rfl hi'

/-- Negative witness on `{0, 1}^2`: a hyperplane family satisfying both `(E1)` (covering) and
`(E2)` (all coordinates appear) that fails `(E3)` (non-redundancy), hence is not essential. -/
theorem exists_not_isEssentialCover_fin_two :
    ∃ (v : Fin 3 → Fin 2 → ℝ) (μ : Fin 3 → ℝ),
      IsHyperplaneCover v μ ∧ (∀ j : Fin 2, ∃ i : Fin 3, v i j ≠ 0) ∧ ¬ IsEssentialCover v μ := by
  let v : Fin 3 → Fin 2 → ℝ := fun i j ↦
    if i = 0 then 1 else if i = 1 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else 0)
  let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨v, μ, ?_, fun j ↦ ⟨0, by simp [v]⟩, fun h ↦ ?_⟩
  · intro x
    cases hx0 : x 0 <;> cases hx1 : x 1
    · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
    · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
    · exact ⟨0, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
    · exact ⟨1, by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1]⟩
  · obtain ⟨x, hx2, huniq⟩ := h.exists_unique_vertex 2
    rw [dotProduct, Fin.sum_univ_two] at hx2
    have hx0 : x 0 = false := by
      cases h0 : x 0
      · rfl
      · simp [v, μ, h0] at hx2
    cases hx1b : x 1
    · exact huniq 1 (by decide) (by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1b])
    · exact huniq 0 (by decide) (by rw [dotProduct, Fin.sum_univ_two]; simp [v, μ, hx0, hx1b])

/-- Normal vectors of the Linial–Radhakrishnan `(m + 1)`-hyperplane essential cover of
`{0, 1}^{2m}`: hyperplane `0` is `x₀ + ... + x_{2m-1} = m`, and hyperplane `r + 1` (`r < m`)
is `x_{2r} - x_{2r+1} = 0`. -/
@[expose]
def linialRadhakrishnanVec (m : ℕ) : Fin (m + 1) → Fin (2 * m) → ℝ :=
  Fin.cases (fun _ ↦ 1)
    (fun r j ↦ if j.val = 2 * r.val then 1 else if j.val = 2 * r.val + 1 then -1 else 0)

/-- Right-hand-side thresholds of the Linial–Radhakrishnan essential cover of `{0, 1}^{2m}`. -/
@[expose]
def linialRadhakrishnanThreshold (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cases (m : ℝ) (fun _ ↦ 0)

private def pairEquivFinTwoMul (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv p := by ext <;> simp only <;> omega
  right_inv j := by ext; simp only; omega

private lemma linialRadhakrishnanVec_zero_dot (m : ℕ) (x : Fin (2 * m) → Bool) :
    linialRadhakrishnanVec m 0 ⬝ᵥ vertex x =
      ∑ r : Fin m, (vertex x (pairEquivFinTwoMul m (r, 0)) +
        vertex x (pairEquivFinTwoMul m (r, 1))) := by
  simp only [linialRadhakrishnanVec, Fin.cases_zero, dotProduct, one_mul]
  rw [← (pairEquivFinTwoMul m).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ ↦ Fin.sum_univ_two _

private lemma linialRadhakrishnanVec_succ_dot (m : ℕ) (r : Fin m) (x : Fin (2 * m) → Bool) :
    linialRadhakrishnanVec m r.succ ⬝ᵥ vertex x =
      vertex x (pairEquivFinTwoMul m (r, 0)) - vertex x (pairEquivFinTwoMul m (r, 1)) := by
  simp only [linialRadhakrishnanVec, Fin.cases_succ, dotProduct]
  rw [← (pairEquivFinTwoMul m).sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single r (fun r' _ hr' ↦ ?_)
    (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans ?_
  · rw [Fin.sum_univ_two]
    have hne : (pairEquivFinTwoMul m (r', 0)).val ≠ 2 * r.val ∧
        (pairEquivFinTwoMul m (r', 0)).val ≠ 2 * r.val + 1 ∧
        (pairEquivFinTwoMul m (r', 1)).val ≠ 2 * r.val ∧
        (pairEquivFinTwoMul m (r', 1)).val ≠ 2 * r.val + 1 := by
      simp [pairEquivFinTwoMul]; omega
    simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  · rw [Fin.sum_univ_two]
    have h0 : (pairEquivFinTwoMul m (r, 0)).val = 2 * r.val := by simp [pairEquivFinTwoMul]
    have h1 : (pairEquivFinTwoMul m (r, 1)).val = 2 * r.val + 1 := by simp [pairEquivFinTwoMul]
    have h1ne : 2 * r.val + 1 ≠ 2 * r.val := by omega
    simp only [h0, h1, ↓reduceIte, h1ne, vertex_apply]
    cases x (pairEquivFinTwoMul m (r, 0)) <;> cases x (pairEquivFinTwoMul m (r, 1)) <;> norm_num

/-- For every `m : ℕ`, the Linial–Radhakrishnan family of `m + 1` hyperplanes forms an essential
cover of `{0, 1}^{2m}`. -/
theorem isEssentialCover_linialRadhakrishnan (m : ℕ) :
    IsEssentialCover (linialRadhakrishnanVec m) (linialRadhakrishnanThreshold m) := by
  refine ⟨fun x ↦ ?_, fun j ↦ ⟨0, by simp [linialRadhakrishnanVec]⟩, fun i ↦ ?_⟩
  · by_cases hpair : ∃ r : Fin m,
        linialRadhakrishnanVec m r.succ ⬝ᵥ vertex x = linialRadhakrishnanThreshold m r.succ
    · obtain ⟨r, hr⟩ := hpair
      exact ⟨r.succ, hr⟩
    · push Not at hpair
      refine ⟨0, ?_⟩
      rw [linialRadhakrishnanVec_zero_dot]
      simp only [linialRadhakrishnanThreshold, Fin.cases_zero]
      have hsum : ∀ r : Fin m,
          vertex x (pairEquivFinTwoMul m (r, 0)) +
            vertex x (pairEquivFinTwoMul m (r, 1)) = 1 := by
        intro r
        have hr := hpair r
        rw [linialRadhakrishnanVec_succ_dot, linialRadhakrishnanThreshold, Fin.cases_succ] at hr
        cases h0 : x (pairEquivFinTwoMul m (r, 0)) <;>
          cases h1 : x (pairEquivFinTwoMul m (r, 1)) <;> simp_all
      rw [Finset.sum_congr rfl fun r _ ↦ hsum r]
      simp
  · refine Fin.cases ?_ (fun r ↦ ?_) i
    · refine ⟨fun j ↦ decide (j.val % 2 = 0), ?_, fun i' hi' ↦ ?_⟩
      · rw [linialRadhakrishnanVec_zero_dot]
        simp only [linialRadhakrishnanThreshold, Fin.cases_zero]
        have hsum : ∀ r : Fin m,
            vertex (fun j ↦ decide (j.val % 2 = 0)) (pairEquivFinTwoMul m (r, 0)) +
              vertex (fun j ↦ decide (j.val % 2 = 0)) (pairEquivFinTwoMul m (r, 1)) = 1 := by
          intro r
          have h0 : (pairEquivFinTwoMul m (r, 0)).val % 2 = 0 := by simp [pairEquivFinTwoMul]
          have h1 : (pairEquivFinTwoMul m (r, 1)).val % 2 = 1 := by simp [pairEquivFinTwoMul]
          simp [h0, h1]
        rw [Finset.sum_congr rfl fun r _ ↦ hsum r]
        simp
      · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi'
        rw [linialRadhakrishnanVec_succ_dot]
        simp only [linialRadhakrishnanThreshold, Fin.cases_succ]
        have h0 : (pairEquivFinTwoMul m (r, 0)).val % 2 = 0 := by simp [pairEquivFinTwoMul]
        have h1 : (pairEquivFinTwoMul m (r, 1)).val % 2 = 1 := by simp [pairEquivFinTwoMul]
        simp [h0, h1]
    · let x : Fin (2 * m) → Bool := fun j ↦ decide (j.val / 2 ≠ r.val ∧ j.val % 2 = 0)
      refine ⟨x, ?_, fun i' hi' ↦ ?_⟩
      · rw [linialRadhakrishnanVec_succ_dot]
        simp only [linialRadhakrishnanThreshold, Fin.cases_succ]
        have h0 : (pairEquivFinTwoMul m (r, 0)).val / 2 = r.val := by simp [pairEquivFinTwoMul]
        have h1 : (pairEquivFinTwoMul m (r, 1)).val / 2 = r.val := by
          simp [pairEquivFinTwoMul]; omega
        simp [x, h0, h1]
      · revert hi'
        refine Fin.cases (fun _ ↦ ?_) (fun r' hr' ↦ ?_) i'
        · rw [linialRadhakrishnanVec_zero_dot]
          simp only [linialRadhakrishnanThreshold, Fin.cases_zero]
          have hpair : ∀ s : Fin m,
              vertex x (pairEquivFinTwoMul m (s, 0)) +
                vertex x (pairEquivFinTwoMul m (s, 1)) = if s = r then 0 else 1 := by
            intro s
            have hd0 : (pairEquivFinTwoMul m (s, 0)).val / 2 = s.val := by simp [pairEquivFinTwoMul]
            have hm0 : (pairEquivFinTwoMul m (s, 0)).val % 2 = 0 := by simp [pairEquivFinTwoMul]
            have hd1 : (pairEquivFinTwoMul m (s, 1)).val / 2 = s.val := by
              simp [pairEquivFinTwoMul]; omega
            have hm1 : (pairEquivFinTwoMul m (s, 1)).val % 2 = 1 := by simp [pairEquivFinTwoMul]
            by_cases hsr : s = r
            · subst hsr; simp [x, hd0, hd1]
            · have hne : s.val ≠ r.val := Fin.val_ne_of_ne hsr
              simp [x, hsr, hd0, hm0, hd1, hm1, hne]
          rw [Finset.sum_congr rfl fun s _ ↦ hpair s,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
          have hrest : ∑ s ∈ Finset.univ.erase r, (if s = r then (0 : ℝ) else 1) =
              ((m - 1 : ℕ) : ℝ) := by
            have hcon : ∑ s ∈ Finset.univ.erase r, (if s = r then (0 : ℝ) else 1) =
                ∑ _s ∈ Finset.univ.erase r, (1 : ℝ) :=
              Finset.sum_congr rfl fun s hs ↦ by simp [Finset.ne_of_mem_erase hs]
            rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          simp only [↓reduceIte, zero_add, hrest]
          have hm1 : 1 ≤ m := Nat.one_le_of_lt r.isLt
          rw [Nat.cast_sub hm1]
          intro h
          norm_num at h
        · have hrne : r' ≠ r := fun h ↦ hr' (congrArg Fin.succ h)
          rw [linialRadhakrishnanVec_succ_dot]
          simp only [linialRadhakrishnanThreshold, Fin.cases_succ]
          have hd0 : (pairEquivFinTwoMul m (r', 0)).val / 2 = r'.val := by simp [pairEquivFinTwoMul]
          have hm0 : (pairEquivFinTwoMul m (r', 0)).val % 2 = 0 := by simp [pairEquivFinTwoMul]
          have hd1 : (pairEquivFinTwoMul m (r', 1)).val / 2 = r'.val := by
            simp [pairEquivFinTwoMul]; omega
          have hm1 : (pairEquivFinTwoMul m (r', 1)).val % 2 = 1 := by simp [pairEquivFinTwoMul]
          have hne : r'.val ≠ r.val := Fin.val_ne_of_ne hrne
          simp [x, hd0, hm0, hd1, hm1, hne]

end Witnesses

/-! ### Alon–Füredi Cube Non-Covering Theorem -/

section AlonFuredi

private def isMultilinear {ι : Type*} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ j : ι, m j ≤ 1

private lemma isMultilinear_zero {ι : Type*} : isMultilinear (0 : MvPolynomial ι ℝ) := by
  intro m hm; simp at hm

private lemma isMultilinear_add {ι : Type*} {p q : MvPolynomial ι ℝ}
    (hp : isMultilinear p) (hq : isMultilinear q) : isMultilinear (p + q) := by
  classical
  intro m hm j
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hp m h j) (fun h ↦ hq m h j)

private lemma isMultilinear_sub {ι : Type*} {p q : MvPolynomial ι ℝ}
    (hp : isMultilinear p) (hq : isMultilinear q) : isMultilinear (p - q) := by
  classical
  rw [sub_eq_add_neg]
  exact isMultilinear_add hp fun m hm j ↦ hq m (by simpa using hm) j

private lemma isMultilinear_C_mul {ι : Type*} (c : ℝ) {p : MvPolynomial ι ℝ}
    (hp : isMultilinear p) : isMultilinear (MvPolynomial.C c * p) := by
  intro m hm j
  by_cases hc : c = 0
  · subst hc; simp at hm
  · have hsupp : (MvPolynomial.C c * p).support ⊆ p.support := by
      intro m' hm'
      rw [MvPolynomial.mem_support_iff] at hm' ⊢
      rw [← MvPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul,
        smul_apply, smul_eq_mul] at hm'
      exact right_ne_zero_of_mul hm'
    exact hp m (hsupp hm) j

private lemma isMultilinear_sum {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ)
    (hf : ∀ a ∈ s, isMultilinear (f a)) : isMultilinear (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMultilinear_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinear_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma prod_X_eq_monomial {ι : Type*} (s : Finset ι) :
    (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial ι ℝ)) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finset_sum_single_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) :
    (∑ k ∈ s, Finsupp.single k (1 : ℕ)) j = if j ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma isMultilinear_prod_X {ι : Type*} (s : Finset ι) :
    isMultilinear (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial ι ℝ)) := by
  classical
  rw [prod_X_eq_monomial]
  intro m hm j
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq
  rw [finset_sum_single_apply]
  split_ifs <;> omega

private lemma eq_zero_of_isMultilinear_of_eval_vertex_eq_zero {ι : Type*}
    {p : MvPolynomial ι ℝ} (hp : isMultilinear p)
    (heq : ∀ x : ι → Bool, MvPolynomial.eval (vertex x) p = 0) :
    p = 0 := by
  classical
  by_contra hp0
  obtain ⟨m, hm, hmin⟩ := p.support.exists_min_image
    (fun m' : ι →₀ ℕ ↦ m'.support.card) (MvPolynomial.support_nonempty.mpr hp0)
  let x : ι → Bool := fun j ↦ decide (j ∈ m.support)
  have heval : MvPolynomial.eval (vertex x) p = p.coeff m := by
    rw [MvPolynomial.eval_eq]
    refine (Finset.sum_eq_single m (fun m' hm' hne' ↦ ?_) (fun h ↦ absurd hm h)).trans ?_
    · have hnsub : ¬ m'.support ⊆ m.support := by
        intro hsub
        by_cases heq_supp : m'.support = m.support
        · apply hne'; ext j
          have hmj := hp m hm j
          have hm'j := hp m' hm' j
          have hmem : j ∈ m.support ↔ j ∈ m'.support := by rw [heq_supp]
          simp only [Finsupp.mem_support_iff, ne_eq] at hmem
          omega
        · exact Nat.not_lt.mpr (hmin m' hm')
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq_supp⟩))
      obtain ⟨j, hjm', hjm⟩ := Finset.not_subset.mp hnsub
      have hmj_pos : 0 < m' j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjm')
      have hx0 : x j = false := decide_eq_false hjm
      have hv0 : vertex x j = 0 := by simp [hx0]
      rw [Finset.prod_eq_zero hjm' (by rw [hv0, zero_pow hmj_pos.ne']), mul_zero]
    · have h1 : ∀ j ∈ m.support, vertex x j ^ m j = 1 := fun j hj ↦ by
        have hx1 : x j = true := decide_eq_true hj
        simp [hx1]
      rw [Finset.prod_eq_one h1, mul_one]
  exact (MvPolynomial.mem_support_iff.mp hm) (heval ▸ heq x)

private noncomputable def multilinearReduce {ι : Type*} (p : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ j ∈ m.support, MvPolynomial.X j

private lemma isMultilinear_multilinearReduce {ι : Type*} (p : MvPolynomial ι ℝ) :
    isMultilinear (multilinearReduce p) :=
  isMultilinear_sum p.support _ fun _ _ ↦ isMultilinear_C_mul _ (isMultilinear_prod_X _)

private lemma eval_multilinearReduce {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → Bool) :
    MvPolynomial.eval (vertex x) (multilinearReduce p) = MvPolynomial.eval (vertex x) p := by
  rw [multilinearReduce, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [MvPolynomial.eval_X, vertex_pow_eq_vertex x j (Finsupp.mem_support_iff.mp hj)]

private lemma totalDegree_multilinearReduce_le {ι : Type*} (p : MvPolynomial ι ℝ) :
    (multilinearReduce p).totalDegree ≤ p.totalDegree := by
  rw [multilinearReduce]
  refine (MvPolynomial.totalDegree_finsetSum p.support _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd m.support _).trans ?_
  calc
    (∑ j ∈ m.support, (MvPolynomial.X j : MvPolynomial ι ℝ).totalDegree)
        ≤ ∑ _j ∈ m.support, 1 := Finset.sum_le_sum fun j _ ↦ by simp
    _ = m.support.card := by simp
    _ = ∑ _j ∈ m.support, 1 := by simp
    _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum fun j hj ↦
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

private noncomputable def oneSubProd {ι : Type*} (s : Finset ι) : MvPolynomial ι ℝ :=
  ∏ j ∈ s, (1 - MvPolynomial.X j)

private lemma oneSubProd_eq_sum_powerset {ι : Type*} (s : Finset ι) :
    oneSubProd s =
      ∑ t ∈ s.powerset, MvPolynomial.C ((-1 : ℝ) ^ t.card) * ∏ j ∈ t, MvPolynomial.X j := by
  classical
  simpa [oneSubProd, map_pow, map_neg, map_one] using
    Finset.prod_sub (fun _ ↦ (1 : MvPolynomial ι ℝ)) MvPolynomial.X s

private lemma isMultilinear_oneSubProd {ι : Type*} (s : Finset ι) :
    isMultilinear (oneSubProd s) := by
  rw [oneSubProd_eq_sum_powerset]
  exact isMultilinear_sum s.powerset _ fun t _ ↦ isMultilinear_C_mul _ (isMultilinear_prod_X t)

private lemma coeff_oneSubProd_sum_single {ι : Type*} (s : Finset ι) :
    (oneSubProd s).coeff (∑ j ∈ s, Finsupp.single j 1) = (-1 : ℝ) ^ s.card := by
  classical
  rw [oneSubProd_eq_sum_powerset, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single s (fun t _ hne ↦ ?_)
    (fun hs ↦ absurd (Finset.mem_powerset_self s) hs)).trans ?_
  · rw [prod_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; apply hne; ext j
      have hj := congr_arg (fun f : ι →₀ ℕ ↦ f j) heq
      simp only [finset_sum_single_apply] at hj
      by_cases hjt : j ∈ t <;> by_cases hjs : j ∈ s <;> simp_all
    · simp
  · rw [prod_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    simp

private lemma card_le_of_cover_sdiff_false {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : κ → ι → ℝ) (μ : κ → ℝ)
    (hcover : ∀ x : ι → Bool, x ≠ (fun _ ↦ false) → ∃ i : κ, v i ⬝ᵥ vertex x = μ i)
    (hmiss : ∀ i : κ, v i ⬝ᵥ vertex (fun _ ↦ false) ≠ μ i) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  let L : κ → MvPolynomial ι ℝ :=
    fun i ↦ ∑ j : ι, MvPolynomial.C (v i j) * MvPolynomial.X j + MvPolynomial.C (-μ i)
  let P : MvPolynomial ι ℝ := ∏ i : κ, L i
  let c : ℝ := MvPolynomial.eval (vertex (fun _ : ι ↦ false)) P
  have hP_eval : ∀ x : ι → Bool,
      MvPolynomial.eval (vertex x) P = ∏ i : κ, (v i ⬝ᵥ vertex x - μ i) := by
    intro x
    simp [P, L, dotProduct, sub_eq_add_neg]
  have hc_ne : c ≠ 0 := by
    change MvPolynomial.eval (vertex (fun _ : ι ↦ false)) P ≠ 0
    rw [hP_eval, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ sub_ne_zero.mpr (hmiss i)
  let Q : MvPolynomial ι ℝ := multilinearReduce P
  let R : MvPolynomial ι ℝ := MvPolynomial.C c * oneSubProd Finset.univ
  have hQ_eq_R : Q = R := by
    refine eq_zero_of_isMultilinear_of_eval_vertex_eq_zero ?_ ?_ |> sub_eq_zero.mp
    · exact isMultilinear_sub (isMultilinear_multilinearReduce P)
        (isMultilinear_C_mul c (isMultilinear_oneSubProd Finset.univ))
    · intro x
      rw [map_sub]
      change MvPolynomial.eval (vertex x) Q - MvPolynomial.eval (vertex x) R = 0
      rw [eval_multilinearReduce]
      by_cases hx : x = fun _ ↦ false
      · subst hx
        have hR0 : MvPolynomial.eval (vertex (fun _ : ι ↦ false)) R = c := by
          simp [R, oneSubProd]
        rw [hR0, sub_self]
      · have hP0 : MvPolynomial.eval (vertex x) P = 0 := by
          rw [hP_eval]
          obtain ⟨i, hi⟩ := hcover x hx
          exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi)
        have hne : ∃ j : ι, x j = true := by
          by_contra hall
          push Not at hall
          exact hx (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
        obtain ⟨j₀, hj₀⟩ := hne
        have hR0 : MvPolynomial.eval (vertex x) R = 0 := by
          simp only [R, oneSubProd, map_mul, MvPolynomial.eval_C, map_prod, map_sub,
            map_one, MvPolynomial.eval_X]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
        rw [hP0, hR0, sub_zero]
  let mUniv : ι →₀ ℕ := ∑ j : ι, Finsupp.single j 1
  have hmUniv_supp : mUniv ∈ R.support := by
    dsimp only [R]
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, coeff_oneSubProd_sum_single]
    exact mul_ne_zero hc_ne (pow_ne_zero _ (by norm_num))
  have hcard_le_R : Fintype.card ι ≤ R.totalDegree := by
    calc
      Fintype.card ι = ∑ _j : ι, 1 := by simp
      _ = ∑ j : ι, mUniv j := Finset.sum_congr rfl fun j _ ↦ by
        simp [mUniv]
      _ ≤ mUniv.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype]
        intro _; rfl
      _ ≤ R.totalDegree := MvPolynomial.le_totalDegree hmUniv_supp
  have hP_deg : P.totalDegree ≤ Fintype.card κ := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ L).trans ?_
    calc
      (∑ i : κ, (L i).totalDegree) ≤ ∑ _i : κ, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
          rw [Finset.sup_le_iff]
          intro j _
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le 1
      _ = Fintype.card κ := by simp
  calc
    Fintype.card ι ≤ R.totalDegree := hcard_le_R
    _ = Q.totalDegree := by rw [hQ_eq_R]
    _ ≤ P.totalDegree := totalDegree_multilinearReduce_le P
    _ ≤ Fintype.card κ := hP_deg

private lemma shift_dotProduct_eq {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (x₀ x : ι → Bool) :
    (fun j ↦ if x₀ j then - u j else u j) ⬝ᵥ vertex x =
      u ⬝ᵥ vertex (fun j ↦ bne (x j) (x₀ j)) - ∑ j : ι, if x₀ j then u j else 0 := by
  simp only [dotProduct, vertex_bne]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hx0 : x₀ j <;> cases hx : x j <;> simp [hx]

/-- **Alon–Füredi Cube Non-Covering Theorem**: if a family of hyperplanes indexed by `κ` covers
every vertex of `{0, 1}^ι` except `x₀`, and misses `x₀`, then `Fintype.card ι ≤ Fintype.card κ`. -/
theorem card_le_of_cover_sdiff_singleton {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : κ → ι → ℝ) (μ : κ → ℝ) (x₀ : ι → Bool)
    (hcover : ∀ x : ι → Bool, x ≠ x₀ → ∃ i : κ, v i ⬝ᵥ vertex x = μ i)
    (hmiss : ∀ i : κ, v i ⬝ᵥ vertex x₀ ≠ μ i) :
    Fintype.card ι ≤ Fintype.card κ := by
  let v' : κ → ι → ℝ := fun i j ↦ if x₀ j then - v i j else v i j
  let μ' : κ → ℝ := fun i ↦ μ i - ∑ j : ι, if x₀ j then v i j else 0
  refine card_le_of_cover_sdiff_false v' μ' ?_ ?_
  · intro x hx
    have hne : (fun j ↦ bne (x j) (x₀ j)) ≠ x₀ := by
      intro heq
      apply hx
      ext j
      have hj := congr_fun heq j
      cases hxj : x j <;> cases hx0j : x₀ j <;> simp_all
    obtain ⟨i, hi⟩ := hcover _ hne
    refine ⟨i, ?_⟩
    rw [shift_dotProduct_eq, hi]
  · intro i
    rw [shift_dotProduct_eq]
    have hbne : (fun j ↦ bne false (x₀ j)) = x₀ := by ext j; cases x₀ j <;> rfl
    rw [hbne]
    exact fun h ↦ hmiss i (by linarith)

/-- Sharpness of `PaperLib.BooleanCube.card_le_of_cover_sdiff_singleton`: the `|ι|` coordinate
hyperplanes `x_j = 1` (`j ∈ ι`) cover `{0, 1}^ι \ {0}` and miss `0`. -/
theorem exists_cover_sdiff_singleton_card_eq (ι : Type*) [Fintype ι] :
    ∃ (v : ι → ι → ℝ) (μ : ι → ℝ) (x₀ : ι → Bool),
      (∀ x : ι → Bool, x ≠ x₀ → ∃ i : ι, v i ⬝ᵥ vertex x = μ i) ∧
      (∀ i : ι, v i ⬝ᵥ vertex x₀ ≠ μ i) := by
  classical
  let v : ι → ι → ℝ := fun i j ↦ if j = i then 1 else 0
  let μ : ι → ℝ := fun _ ↦ 1
  let x₀ : ι → Bool := fun _ ↦ false
  refine ⟨v, μ, x₀, fun x hx ↦ ?_, fun i ↦ ?_⟩
  · have hne : ∃ i : ι, x i = true := by
      by_contra hall
      push Not at hall
      exact hx (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    simp only [v, μ, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, vertex_apply, hi]
  · simp [v, μ, x₀, dotProduct]

end AlonFuredi

/-! ### Linial–Radhakrishnan Support Bound and $\Omega(\sqrt{n})$ Lower Bound -/

section SupportBound

private lemma card_sign_support_le_card_sub_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (hcov : IsHyperplaneCover v μ) (i : κ)
    (hzero : μ i = 0) (hmiss : ∀ i' : κ, i' ≠ i → 0 ≠ μ i')
    (S : Finset ι) (sgn : ℝ) (hsgn : ∀ j ∈ S, 0 < sgn * v i j) :
    S.card ≤ Fintype.card κ - 1 := by
  classical
  let ι' := {j : ι // j ∈ S}
  let κ' := {i' : κ // i' ≠ i}
  let w : κ' → ι' → ℝ := fun i' j ↦ v i'.val j.val
  let ν : κ' → ℝ := fun i' ↦ μ i'.val
  have hle := card_le_of_cover_sdiff_singleton w ν (fun _ ↦ false) (fun y hy ↦ ?_) (fun i' ↦ ?_)
  · have hcardκ : Fintype.card κ' = Fintype.card κ - 1 := by simp [κ']
    simpa [ι', hcardκ, Fintype.card_coe] using hle
  · let yExt : ι → Bool := fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else false
    have hy_ne : ∃ j₀ : ι', y j₀ = true := by
      by_contra hall
      push Not at hall
      exact hy (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j₀, hj₀⟩ := hy_ne
    have hdot_pos : 0 < sgn * (v i ⬝ᵥ vertex yExt) := by
      simp only [dotProduct, Finset.mul_sum]
      have hterm_nonneg : ∀ j : ι, 0 ≤ sgn * (v i j * vertex yExt j) := by
        intro j
        by_cases hj : j ∈ S
        · rw [← mul_assoc]
          exact mul_nonneg (hsgn j hj).le (vertex_nonneg yExt j)
        · simp [yExt, hj]
      refine Finset.sum_pos' (fun j _ ↦ hterm_nonneg j) ⟨j₀.val, Finset.mem_univ j₀.val, ?_⟩
      rw [← mul_assoc]
      have hval : vertex yExt j₀.val = 1 := by simp [yExt, j₀.property, hj₀]
      rw [hval, mul_one]
      exact hsgn j₀.val j₀.property
    have hne_i : v i ⬝ᵥ vertex yExt ≠ μ i := by
      rw [hzero]
      intro h0
      rw [h0, mul_zero] at hdot_pos
      exact lt_irrefl 0 hdot_pos
    obtain ⟨i', hi'⟩ := hcov yExt
    have hi'ne : i' ≠ i := fun heq ↦ hne_i (heq ▸ hi')
    refine ⟨⟨i', hi'ne⟩, ?_⟩
    dsimp only [w, ν]
    rw [← hi']
    simp only [dotProduct]
    have hsum_sub : (∑ j : ι', v i' j.val * vertex y j) =
        ∑ j ∈ S, v i' j * vertex yExt j := by
      have h1 : (∑ j : ι', v i' j.val * vertex y j) =
          ∑ j : ι', v i' j.val * vertex yExt j.val :=
        Finset.sum_congr rfl fun j _ ↦ by simp [yExt, j.property]
      rw [h1]
      exact (Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun j ↦ v i' j * vertex yExt j)).symm
    rw [hsum_sub]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    simp [yExt, hjS]
  · simp only [w, ν, dotProduct, vertex_false, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hmiss i'.val i'.property

/-- **Linial–Radhakrishnan Support Bound** (sharp form): in any essential cover `(v, μ)` of
`{0, 1}^ι` by `κ` hyperplanes, every hyperplane has support size at most `2 * |κ| - 2`. -/
theorem card_rowSupport_le_two_mul_sub_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (h : IsEssentialCover v μ) (i : κ) :
    (rowSupport v i).card ≤ 2 * Fintype.card κ - 2 := by
  classical
  obtain ⟨x₀, hxi, huniq⟩ := h.exists_unique_vertex i
  let v' : κ → ι → ℝ := fun i' j ↦ if x₀ j then - v i' j else v i' j
  let μ' : κ → ℝ := fun i' ↦ μ i' - ∑ j : ι, if x₀ j then v i' j else 0
  have hcov' : IsHyperplaneCover v' μ' := by
    intro x
    obtain ⟨i', hi'⟩ := h.isHyperplaneCover (fun j ↦ bne (x j) (x₀ j))
    refine ⟨i', ?_⟩
    rw [shift_dotProduct_eq, hi']
  have hbne : (fun j ↦ bne false (x₀ j)) = x₀ := by ext j; cases x₀ j <;> rfl
  have hμi : μ' i = 0 := by
    have h0 := shift_dotProduct_eq (v i) x₀ (fun _ ↦ false)
    rw [hbne, hxi, vertex_false, dotProduct_zero] at h0
    linarith
  have hmiss' : ∀ i' : κ, i' ≠ i → 0 ≠ μ' i' := by
    intro i' hi' h0
    have h1 := shift_dotProduct_eq (v i') x₀ (fun _ ↦ false)
    rw [hbne, vertex_false, dotProduct_zero] at h1
    exact huniq i' hi' (by linarith)
  let Spos : Finset ι := Finset.univ.filter (fun j ↦ 0 < v' i j)
  let Sneg : Finset ι := Finset.univ.filter (fun j ↦ v' i j < 0)
  have hSpos_le : Spos.card ≤ Fintype.card κ - 1 :=
    card_sign_support_le_card_sub_one hcov' i hμi hmiss' Spos 1 fun j hj ↦ by
      simpa [Spos] using (Finset.mem_filter.mp hj).2
  have hSneg_le : Sneg.card ≤ Fintype.card κ - 1 :=
    card_sign_support_le_card_sub_one hcov' i hμi hmiss' Sneg (-1) fun j hj ↦ by
      have hj' : v' i j < 0 := (Finset.mem_filter.mp hj).2
      linarith
  have hunion : rowSupport v i = Spos ∪ Sneg := by
    ext j
    simp only [mem_rowSupport_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Spos, Sneg]
    constructor
    · intro hv
      by_cases hx0 : x₀ j
      · rcases lt_or_gt_of_ne hv with hlt | hgt
        · left; simp [v', hx0, hlt]
        · right; simp [v', hx0, hgt]
      · rcases lt_or_gt_of_ne hv with hlt | hgt
        · right; simp [v', hx0, hlt]
        · left; simp [v', hx0, hgt]
    · rintro (hpos | hneg)
      · by_cases hx0 : x₀ j <;> simp_all [v'] <;> linarith
      · by_cases hx0 : x₀ j <;> simp_all [v'] <;> linarith
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : 0 < v' i j := (Finset.mem_filter.mp hj1).2
    have h2 : v' i j < 0 := (Finset.mem_filter.mp hj2).2
    linarith
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hκ : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

/-- **Linial–Radhakrishnan Support Bound**: in any essential cover `(v, μ)` of `{0, 1}^ι` by
`κ` hyperplanes, every hyperplane has support size at most `2 * |κ|`. -/
theorem card_rowSupport_le_two_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (h : IsEssentialCover v μ) (i : κ) :
    (rowSupport v i).card ≤ 2 * Fintype.card κ :=
  (card_rowSupport_le_two_mul_sub_two h i).trans (Nat.sub_le _ _)

/-- **Linial–Radhakrishnan Quadratic Lower Bound** (sharp form): any essential cover of
`{0, 1}^ι` by `κ` hyperplanes satisfies `|ι| ≤ 2 * |κ| * (|κ| - 1)`. -/
theorem card_le_two_mul_mul_sub_one_of_isEssentialCover {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (h : IsEssentialCover v μ) :
    Fintype.card ι ≤ 2 * Fintype.card κ * (Fintype.card κ - 1) := by
  classical
  have hsub : (Finset.univ : Finset ι) ⊆ Finset.univ.biUnion (fun i : κ ↦ rowSupport v i) := by
    intro j _
    obtain ⟨i, hi⟩ := h.exists_entry_ne_zero j
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_rowSupport_iff.mpr hi⟩
  have hmul : Fintype.card κ * (2 * Fintype.card κ - 2) =
      2 * Fintype.card κ * (Fintype.card κ - 1) := by
    have h2 : 2 * Fintype.card κ - 2 = 2 * (Fintype.card κ - 1) := by omega
    rw [h2]
    ring
  calc
    Fintype.card ι = (Finset.univ : Finset ι).card := rfl
    _ ≤ (Finset.univ.biUnion (fun i : κ ↦ rowSupport v i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : κ, (rowSupport v i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : κ, (2 * Fintype.card κ - 2) :=
      Finset.sum_le_sum fun i _ ↦ card_rowSupport_le_two_mul_sub_two h i
    _ = Fintype.card κ * (2 * Fintype.card κ - 2) := by simp
    _ = 2 * Fintype.card κ * (Fintype.card κ - 1) := hmul

/-- **Linial–Radhakrishnan $\Omega(\sqrt{n})$ Lower Bound**: any essential cover of `{0, 1}^ι` by
`κ` hyperplanes satisfies `|ι| ≤ 2 * |κ| ^ 2`. -/
theorem card_le_two_mul_sq_of_isEssentialCover {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (h : IsEssentialCover v μ) :
    Fintype.card ι ≤ 2 * Fintype.card κ ^ 2 := by
  calc
    Fintype.card ι ≤ 2 * Fintype.card κ * (Fintype.card κ - 1) :=
      card_le_two_mul_mul_sub_one_of_isEssentialCover h
    _ ≤ 2 * Fintype.card κ * Fintype.card κ :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 * Fintype.card κ ^ 2 := by ring

end SupportBound

end PaperLib.BooleanCube

/-! ### Matrix Interface and Saxton's Permanent Conjecture -/

namespace PaperLib.Matrix

section EssentialMatrix

variable {κ ι : Type*} [Fintype ι]

/-- A real `κ × ι` matrix `V` is **essential** if there exists a threshold vector `μ : κ → ℝ`
such that the rows of `V` with thresholds `μ` form an essential cover of `{0, 1}^ι`. -/
@[expose]
def IsEssential (V : _root_.Matrix κ ι ℝ) : Prop :=
  ∃ μ : κ → ℝ, BooleanCube.IsEssentialCover V μ

/-- Definitional unfolding of `PaperLib.Matrix.IsEssential`. -/
lemma isEssential_def (V : _root_.Matrix κ ι ℝ) :
    IsEssential V = (∃ μ : κ → ℝ, BooleanCube.IsEssentialCover V μ) := rfl

/-- Existential characterization of `PaperLib.Matrix.IsEssential`. -/
@[grind =]
lemma isEssential_iff (V : _root_.Matrix κ ι ℝ) :
    IsEssential V ↔ ∃ μ : κ → ℝ, BooleanCube.IsEssentialCover V μ := Iff.rfl

/-- Simultaneously relabeling rows and columns via equivalences preserves
`PaperLib.Matrix.IsEssential`. -/
lemma isEssential_submatrix_iff {κ' ι' : Type*} [Fintype ι']
    (V : _root_.Matrix κ ι ℝ) (eκ : κ' ≃ κ) (eι : ι' ≃ ι) :
    IsEssential (V.submatrix eκ eι) ↔ IsEssential V := by
  refine ⟨fun ⟨μ', hμ'⟩ ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · refine ⟨μ' ∘ eκ.symm, ?_⟩
    have hcols : BooleanCube.IsEssentialCover (fun i j ↦ V (eκ i) j) μ' :=
      (BooleanCube.isEssentialCover_relabelCols_iff (fun i j ↦ V (eκ i) j) μ' eι).mp hμ'
    have hrows : BooleanCube.IsEssentialCover
        (fun i ↦ V (eκ (eκ.symm i))) (μ' ∘ eκ.symm) :=
      (BooleanCube.isEssentialCover_relabelRows_iff
        (fun i j ↦ V (eκ i) j) μ' eκ.symm).mpr hcols
    simpa [Function.comp_def] using hrows
  · refine ⟨μ ∘ eκ, ?_⟩
    have hrows : BooleanCube.IsEssentialCover (fun i ↦ V (eκ i)) (μ ∘ eκ) :=
      (BooleanCube.isEssentialCover_relabelRows_iff V μ eκ).mpr hμ
    exact (BooleanCube.isEssentialCover_relabelCols_iff
      (fun i j ↦ V (eκ i) j) (μ ∘ eκ) eι).mpr hrows

/-- Relabeling rows via an equivalence preserves `PaperLib.Matrix.IsEssential`. -/
lemma isEssential_relabelRows_iff {κ' : Type*} (V : _root_.Matrix κ ι ℝ) (e : κ' ≃ κ) :
    IsEssential (V.submatrix e id) ↔ IsEssential V :=
  isEssential_submatrix_iff V e (Equiv.refl ι)

/-- Relabeling columns via an equivalence preserves `PaperLib.Matrix.IsEssential`. -/
lemma isEssential_relabelCols_iff {ι' : Type*} [Fintype ι']
    (V : _root_.Matrix κ ι ℝ) (e : ι' ≃ ι) :
    IsEssential (V.submatrix id e) ↔ IsEssential V :=
  isEssential_submatrix_iff V (Equiv.refl κ) e

/-- Any essential matrix has a nonempty row index type `κ`. -/
lemma IsEssential.nonempty_rows {V : _root_.Matrix κ ι ℝ} (h : IsEssential V) : Nonempty κ :=
  let ⟨_, hμ⟩ := h
  hμ.nonempty_rows

/-- Over an empty column index `ι`, an essential matrix has at most one row. -/
lemma IsEssential.subsingleton_rows_of_isEmpty [IsEmpty ι] {V : _root_.Matrix κ ι ℝ}
    (h : IsEssential V) : Subsingleton κ :=
  let ⟨_, hμ⟩ := h
  hμ.subsingleton_rows_of_isEmpty

/-- Any essential matrix with at least one column has at least `2` rows. -/
lemma IsEssential.two_le_card_of_nonempty [Nonempty ι] [Fintype κ] {V : _root_.Matrix κ ι ℝ}
    (h : IsEssential V) : 2 ≤ Fintype.card κ :=
  let ⟨_, hμ⟩ := h
  hμ.two_le_card_of_nonempty

/-- In any essential `κ × ι` matrix, every row has support cardinality at most `2 * |κ| - 2`. -/
theorem IsEssential.card_rowSupport_le_two_mul_sub_two [Fintype κ] {V : _root_.Matrix κ ι ℝ}
    (h : IsEssential V) (i : κ) :
    (BooleanCube.rowSupport V i).card ≤ 2 * Fintype.card κ - 2 :=
  let ⟨_, hμ⟩ := h
  BooleanCube.card_rowSupport_le_two_mul_sub_two hμ i

/-- In any essential `κ × ι` matrix, every row has support cardinality at most `2 * |κ|`. -/
theorem IsEssential.card_rowSupport_le_two_mul [Fintype κ] {V : _root_.Matrix κ ι ℝ}
    (h : IsEssential V) (i : κ) :
    (BooleanCube.rowSupport V i).card ≤ 2 * Fintype.card κ :=
  let ⟨_, hμ⟩ := h
  BooleanCube.card_rowSupport_le_two_mul hμ i

/-- Any essential `κ × ι` matrix satisfies `|ι| ≤ 2 * |κ| * (|κ| - 1)`. -/
theorem IsEssential.card_cols_le_two_mul_mul_sub_one [Fintype κ] {V : _root_.Matrix κ ι ℝ}
    (h : IsEssential V) :
    Fintype.card ι ≤ 2 * Fintype.card κ * (Fintype.card κ - 1) :=
  let ⟨_, hμ⟩ := h
  BooleanCube.card_le_two_mul_mul_sub_one_of_isEssentialCover hμ

/-- Any essential `κ × ι` matrix satisfies `|ι| ≤ 2 * |κ| ^ 2`. -/
theorem IsEssential.card_cols_le_two_mul_sq [Fintype κ] {V : _root_.Matrix κ ι ℝ}
    (h : IsEssential V) :
    Fintype.card ι ≤ 2 * Fintype.card κ ^ 2 :=
  let ⟨_, hμ⟩ := h
  BooleanCube.card_le_two_mul_sq_of_isEssentialCover hμ

/-- Positive witness of an essential `2 × 2` real matrix. -/
theorem exists_isEssential_fin_two :
    ∃ V : _root_.Matrix (Fin 2) (Fin 2) ℝ, IsEssential V :=
  let ⟨v, μ, h⟩ := BooleanCube.exists_isEssentialCover_fin_two
  ⟨v, μ, h⟩

/-- Negative witness: the `2 × 2` identity matrix has no zero row or zero column, yet is not
essential. -/
theorem exists_not_isEssential_fin_two :
    ∃ V : _root_.Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : Fin 2, ∃ i : Fin 2, V i j ≠ 0) ∧ ¬ IsEssential V := by
  refine ⟨1, fun j ↦ ⟨j, by simp⟩, fun ⟨μ, h⟩ ↦ ?_⟩
  have hμ0 : μ 0 = 0 ∨ μ 0 = 1 := by
    obtain ⟨x, hx, _⟩ := h.exists_unique_vertex 0
    have hdot : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 ⬝ᵥ BooleanCube.vertex x =
        BooleanCube.vertex x 0 := by
      rw [dotProduct, Fin.sum_univ_two]; simp
    rw [hdot] at hx
    rw [← hx]
    exact BooleanCube.vertex_eq_zero_or_one x 0
  have hμ1 : μ 1 = 0 ∨ μ 1 = 1 := by
    obtain ⟨y, hy, _⟩ := h.exists_unique_vertex 1
    have hdot : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 ⬝ᵥ BooleanCube.vertex y =
        BooleanCube.vertex y 1 := by
      rw [dotProduct, Fin.sum_univ_two]; simp
    rw [hdot] at hy
    rw [← hy]
    exact BooleanCube.vertex_eq_zero_or_one y 1
  let z : Fin 2 → Bool := fun j ↦ decide (μ j = 0)
  obtain ⟨i, hi⟩ := h.isHyperplaneCover z
  fin_cases i
  · change (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 ⬝ᵥ BooleanCube.vertex z = μ 0 at hi
    have hdot : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 ⬝ᵥ BooleanCube.vertex z =
        BooleanCube.vertex z 0 := by
      rw [dotProduct, Fin.sum_univ_two]; simp
    rw [hdot] at hi
    rcases hμ0 with h0 | h0 <;> simp [z, h0] at hi
  · change (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 ⬝ᵥ BooleanCube.vertex z = μ 1 at hi
    have hdot : (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 ⬝ᵥ BooleanCube.vertex z =
        BooleanCube.vertex z 1 := by
      rw [dotProduct, Fin.sum_univ_two]; simp
    rw [hdot] at hi
    rcases hμ1 with h1 | h1 <;> simp [z, h1] at hi

end EssentialMatrix

/-! ### Saxton's Permanent Conjecture -/

section SaxtonConjecture

/-- The Hall-type row-union support condition appearing in Saxton's permanent conjecture: for
every subset `J` of rows of `B : Matrix κ ι ℝ`, the union of column supports of rows in `J` has
cardinality at least `2 * |J| - 1`. -/
@[expose]
def HasSaxtonSupportCondition {κ ι : Type*} [Fintype ι] (B : _root_.Matrix κ ι ℝ) : Prop :=
  by classical exact
    ∀ J : Finset κ, 2 * J.card - 1 ≤ (J.biUnion (fun j ↦ BooleanCube.rowSupport B j)).card

/-- Definitional unfolding of `PaperLib.Matrix.HasSaxtonSupportCondition`. -/
lemma hasSaxtonSupportCondition_def {κ ι : Type*} [Fintype ι] (B : _root_.Matrix κ ι ℝ) :
    HasSaxtonSupportCondition B = by
      classical exact
        ∀ J : Finset κ, 2 * J.card - 1 ≤ (J.biUnion (fun j ↦ BooleanCube.rowSupport B j)).card :=
  rfl

/-- Characterization of `PaperLib.Matrix.HasSaxtonSupportCondition`. -/
@[grind =]
lemma hasSaxtonSupportCondition_iff {κ ι : Type*} [Fintype ι] (B : _root_.Matrix κ ι ℝ) :
    HasSaxtonSupportCondition B ↔ by
      classical exact
        ∀ J : Finset κ, 2 * J.card - 1 ≤ (J.biUnion (fun j ↦ BooleanCube.rowSupport B j)).card :=
  Iff.rfl

/-- **Saxton's Permanent Conjecture** at dimensions `m × n`: every `m × n` real matrix satisfying
`PaperLib.Matrix.HasSaxtonSupportCondition` contains an `m × m` submatrix with nonzero
permanent. -/
@[expose]
def SaxtonPermanentConjectureAt (m n : ℕ) : Prop :=
  ∀ B : _root_.Matrix (Fin m) (Fin n) ℝ, HasSaxtonSupportCondition B →
    ∃ f : Fin m ↪ Fin n, (B.submatrix id f).permanent ≠ 0

/-- Definitional unfolding of `PaperLib.Matrix.SaxtonPermanentConjectureAt`. -/
lemma saxtonPermanentConjectureAt_def (m n : ℕ) :
    SaxtonPermanentConjectureAt m n =
      (∀ B : _root_.Matrix (Fin m) (Fin n) ℝ, HasSaxtonSupportCondition B →
        ∃ f : Fin m ↪ Fin n, (B.submatrix id f).permanent ≠ 0) := rfl

/-- **Saxton's Permanent Conjecture** (Saxton 2013): for all `m, n : ℕ`, every `m × n` real
matrix satisfying `PaperLib.Matrix.HasSaxtonSupportCondition` contains an `m × m` submatrix with
nonzero permanent. -/
@[expose]
def SaxtonPermanentConjecture : Prop :=
  ∀ m n : ℕ, SaxtonPermanentConjectureAt m n

/-- Definitional unfolding of `PaperLib.Matrix.SaxtonPermanentConjecture`. -/
lemma saxtonPermanentConjecture_def :
    SaxtonPermanentConjecture = (∀ m n : ℕ, SaxtonPermanentConjectureAt m n) := rfl

private lemma hasSaxtonSupportCondition_submatrix_iff {κ κ' ι ι' : Type*}
    [Fintype ι] [Fintype ι'] (B : _root_.Matrix κ ι ℝ) (eκ : κ' ≃ κ) (eι : ι' ≃ ι) :
    HasSaxtonSupportCondition (B.submatrix eκ eι) ↔ HasSaxtonSupportCondition B := by
  classical
  have hbi : ∀ J' : Finset κ',
      ((J'.biUnion (fun j' ↦ BooleanCube.rowSupport (B.submatrix eκ eι) j')).image eι) =
        (J'.image eκ).biUnion (fun j ↦ BooleanCube.rowSupport B j) := by
    intro J'
    ext i
    simp only [Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨i', ⟨j', hj', hne⟩, rfl⟩
      rw [BooleanCube.mem_rowSupport_iff (v := B.submatrix eκ eι),
        _root_.Matrix.submatrix_apply] at hne
      exact ⟨eκ j', ⟨j', hj', rfl⟩, BooleanCube.mem_rowSupport_iff.mpr hne⟩
    · rintro ⟨j, ⟨j', hj', rfl⟩, hne⟩
      rw [BooleanCube.mem_rowSupport_iff (v := B)] at hne
      refine ⟨eι.symm i, ⟨j', hj', ?_⟩, eι.apply_symm_apply _⟩
      rw [BooleanCube.mem_rowSupport_iff (v := B.submatrix eκ eι), _root_.Matrix.submatrix_apply]
      simpa using hne
  refine ⟨fun h J ↦ ?_, fun h J' ↦ ?_⟩
  · let J' : Finset κ' := J.image eκ.symm
    have hcardJ : J'.card = J.card := Finset.card_image_of_injective J eκ.symm.injective
    have hJimg : J'.image eκ = J := by ext j; simp [J']
    have hcardU : (J.biUnion (fun j ↦ BooleanCube.rowSupport B j)).card =
        (J'.biUnion (fun j' ↦ BooleanCube.rowSupport (B.submatrix eκ eι) j')).card := by
      rw [← hJimg, ← hbi J', Finset.card_image_of_injective _ eι.injective]
    rw [← hcardJ, hcardU]
    exact h J'
  · have hcardJ : (J'.image eκ).card = J'.card := Finset.card_image_of_injective J' eκ.injective
    have hcardU : (J'.biUnion (fun j' ↦ BooleanCube.rowSupport (B.submatrix eκ eι) j')).card =
        ((J'.image eκ).biUnion (fun j ↦ BooleanCube.rowSupport B j)).card := by
      rw [← hbi J', Finset.card_image_of_injective _ eι.injective]
    rw [← hcardJ, hcardU]
    exact h (J'.image eκ)

private lemma exists_embedding_permanent_ne_zero_submatrix_iff {κ κ' ι ι' : Type*}
    [DecidableEq κ] [Fintype κ] [DecidableEq κ'] [Fintype κ']
    (B : _root_.Matrix κ ι ℝ) (eκ : κ' ≃ κ) (eι : ι' ≃ ι) :
    (∃ f' : κ' ↪ ι', ((B.submatrix eκ eι).submatrix id f').permanent ≠ 0) ↔
      (∃ f : κ ↪ ι, (B.submatrix id f).permanent ≠ 0) := by
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨eκ.symm.toEmbedding.trans (f'.trans eι.toEmbedding), ?_⟩
    convert hf' using 1
    rw [← _root_.Matrix.permanent_submatrix_equiv _ eκ eκ, _root_.Matrix.submatrix_submatrix,
      _root_.Matrix.submatrix_submatrix]
    congr 1
    ext k j
    simp
  · rintro ⟨f, hf⟩
    refine ⟨eκ.toEmbedding.trans (f.trans eι.symm.toEmbedding), ?_⟩
    convert hf using 1
    rw [← _root_.Matrix.permanent_submatrix_equiv _ eκ.symm eκ.symm,
      _root_.Matrix.submatrix_submatrix, _root_.Matrix.submatrix_submatrix]
    congr 1
    ext k j
    simp

/-- Equivalence between choosing an injective column selection `f : κ ↪ ι` and choosing an
explicit `Finset ι` of columns equipped with a bijection `κ ≃ S` in Saxton's conjecture. -/
theorem exists_embedding_permanent_ne_zero_iff_finset {κ ι : Type*} [DecidableEq κ] [Fintype κ]
    (B : _root_.Matrix κ ι ℝ) :
    (∃ f : κ ↪ ι, (B.submatrix id f).permanent ≠ 0) ↔
      ∃ (S : Finset ι) (e : κ ≃ S), (B.submatrix id (fun k ↦ (e k).val)).permanent ≠ 0 := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let S : Finset ι := Finset.univ.map f
    let e : κ ≃ S :=
      { toFun := fun k ↦ ⟨f k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
        invFun := fun s ↦ Classical.choose (Finset.mem_map.mp s.property)
        left_inv := fun k ↦ f.injective (Classical.choose_spec
          (Finset.mem_map.mp (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩))).2
        right_inv := fun s ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp s.property)).2 }
    exact ⟨S, e, by convert hf using 2⟩
  · rintro ⟨S, e, he⟩
    exact ⟨⟨fun k ↦ (e k).val, fun _ _ hab ↦ e.injective (Subtype.ext hab)⟩, he⟩

/-- Arbitrary-index-type transfer of `PaperLib.Matrix.SaxtonPermanentConjecture`. -/
theorem SaxtonPermanentConjecture.forall_fintype (h : SaxtonPermanentConjecture)
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] (B : _root_.Matrix κ ι ℝ)
    (hB : HasSaxtonSupportCondition B) :
    ∃ f : κ ↪ ι, (B.submatrix id f).permanent ≠ 0 := by
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hB' : HasSaxtonSupportCondition (B.submatrix eκ eι) :=
    (hasSaxtonSupportCondition_submatrix_iff B eκ eι).mpr hB
  obtain ⟨f', hf'⟩ := h (Fintype.card κ) (Fintype.card ι) (B.submatrix eκ eι) hB'
  exact (exists_embedding_permanent_ne_zero_submatrix_iff B eκ eι).mp ⟨f', hf'⟩

/-- Equivalence between `PaperLib.Matrix.SaxtonPermanentConjecture` on `Fin m × Fin n` and its
formulation over arbitrary finite types `κ, ι : Type`. -/
theorem saxtonPermanentConjecture_iff_forall_fintype :
    SaxtonPermanentConjecture ↔
      ∀ {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] (B : _root_.Matrix κ ι ℝ),
        HasSaxtonSupportCondition B → ∃ f : κ ↪ ι, (B.submatrix id f).permanent ≠ 0 :=
  ⟨fun h _ _ _ _ _ B hB ↦ h.forall_fintype B hB, fun h _ _ B hB ↦ h B hB⟩

/-- Unconditional `m = 0` base case of Saxton's permanent conjecture. -/
theorem saxtonPermanentConjectureAt_zero (n : ℕ) : SaxtonPermanentConjectureAt 0 n := by
  intro B _
  refine ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, ?_⟩
  simp [_root_.Matrix.permanent_isEmpty]

/-- Unconditional `m = 1` base case of Saxton's permanent conjecture. -/
theorem saxtonPermanentConjectureAt_one (n : ℕ) : SaxtonPermanentConjectureAt 1 n := by
  intro B hB
  have hJ := hB {0}
  simp only [Finset.card_singleton, mul_one] at hJ
  have hne : (BooleanCube.rowSupport B 0).Nonempty :=
    Finset.card_pos.mp (by simpa using hJ)
  obtain ⟨j, hj⟩ := hne
  have hBj : B 0 j ≠ 0 := BooleanCube.mem_rowSupport_iff.mp hj
  refine ⟨⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
  rw [_root_.Matrix.permanent_unique]
  exact hBj

/-- Sharpness witness for `PaperLib.Matrix.HasSaxtonSupportCondition`: the `2 × 2` Hadamard-type
matrix `[[1, 1], [1, -1]]` satisfies Hall's condition `|N(J)| ≥ |J|` for every `J`, yet fails the
`2 * |J| - 1` union bound at `J = {0, 1}` and has zero permanent. -/
theorem exists_not_hasSaxtonSupportCondition_permanent_eq_zero :
    ∃ B : _root_.Matrix (Fin 2) (Fin 2) ℝ,
      (∀ J : Finset (Fin 2), J.card ≤ (J.biUnion (fun j ↦ BooleanCube.rowSupport B j)).card) ∧
      ¬ HasSaxtonSupportCondition B ∧
      ∀ f : Fin 2 ↪ Fin 2, (B.submatrix id f).permanent = 0 := by
  let B : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  have hsupp : ∀ i : Fin 2, BooleanCube.rowSupport B i = Finset.univ := by
    intro i
    ext j
    simp only [Finset.mem_univ, iff_true]
    rw [BooleanCube.mem_rowSupport_iff (v := B)]
    dsimp [B]
    split_ifs <;> norm_num
  refine ⟨B, fun J ↦ ?_, ?_, fun f ↦ ?_⟩
  · by_cases hJ : J.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hJ
      have huniv : J.biUnion (fun j ↦ BooleanCube.rowSupport B j) = Finset.univ := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
        exact ⟨i₀, hi₀, by simp [hsupp i₀]⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_univ J).trans_eq (Fintype.card_fin 2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
      simp
  · intro h
    have hJ := h Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hJ
    norm_num at hJ
    exact absurd (lt_of_lt_of_le (by decide : 2 < 3)
      (hJ.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)))) (lt_irrefl 2)
  · have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, rfl⟩
    let σ : Equiv.Perm (Fin 2) := Equiv.ofBijective f hbij
    have hsub : B.submatrix id f = B.submatrix id σ := rfl
    rw [hsub, _root_.Matrix.permanent_permute_rows, _root_.Matrix.permanent]
    let e : Bool ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun b ↦ if b then 1 else Equiv.swap 0 1
        invFun := fun τ ↦ decide (τ 0 = 0)
        left_inv := fun b ↦ by cases b <;> decide
        right_inv := fun τ ↦ by
          ext i
          fin_cases i
          · by_cases h0 : τ 0 = 0
            · simp [h0]
            · have h1 : τ 0 = 1 := Fin.ext (by have := (τ 0).isLt; omega)
              simp [h1]
          · have hinj := τ.injective
            by_cases h0 : τ 0 = 0
            · have hne : τ 1 ≠ 0 := fun h ↦ absurd (hinj (h.trans h0.symm)) (by decide)
              have h1 : τ 1 = 1 := Fin.ext (by have := (τ 1).isLt; omega)
              simp [h0, h1]
            · have h1 : τ 1 = 0 := by
                by_contra hne
                have hτ0 : τ 0 = 1 := Fin.ext (by have := (τ 0).isLt; omega)
                have hτ1 : τ 1 = 1 := Fin.ext (by have := (τ 1).isLt; omega)
                exact absurd (hinj (hτ1.trans hτ0.symm)) (by decide)
              simp [h0, h1] }
    rw [← e.sum_comp, Fintype.sum_bool]
    simp [e, B, Fin.prod_univ_two]

end SaxtonConjecture

end PaperLib.Matrix
