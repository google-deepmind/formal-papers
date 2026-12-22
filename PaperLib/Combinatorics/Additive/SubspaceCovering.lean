module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parallel Subspace Coverings and Dimension-Filling Subsets in $\mathbb{R}^d$ and $\mathbb{Z}^d$

This module develops parallel linear subspace coverings of subsets of $\mathbb{R}^d$, the
bounded-subset dimension-filling transversal principle, and its application to integer-lattice
sets whose medium-sized subsets all have near-linear doubling:

1. **Parallel subspace covering and non-covering predicates**:
   `Set.IsCoveredByParallelSubspaces t k A` asserts that $A \subseteq \mathbb{R}^d$ lies in at
   most $t$ translates of a linear subspace $W \le \mathbb{R}^d$ with
   $\mathrm{finrank}_{\mathbb{R}} W \le k$, and `Set.NotCoveredByParallelSubspaces t k A` is its
   negation $P(A; t, k, d)$. We establish monotonicity in $(t, k, A)$, boundary cases ($k = 0$,
   $t = 0$, $d \le k$), the exact-dimension characterization (`Module.finrank ℝ W = k` for
   $k \le d$), and the parallel affine hyperplane characterization for $k = d - 1$ ($1 \le d$) via
   level sets of a nonzero linear functional $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to_{\mathbb{R}}
   \mathbb{R}$.
2. **Bounded-subset dimension-filling lemma**: `Set.exists_finset_notCoveredByParallelSubspaces`
   proves by induction on $k < d$ that for every $t \ge 1$, there exist $C, T \in \mathbb{N}$
   ($T \ge 1$) depending only on $(d, t, k)$ such that every (possibly infinite) subset
   $A \subseteq \mathbb{R}^d$ not covered by $T$ parallel subspaces of dimension at most $k$
   contains a finite subset $X \subseteq A$ of cardinality $\#X \le C$ not covered by $t$ parallel
   subspaces of dimension at most $k$.
3. **Integer lattice non-covering and medium-sized subset sumset bound**:
   `Int.castRealVec` embeds $\mathbb{Z}^d$ additively into $\mathbb{R}^d$; its full range satisfies
   `Set.NotCoveredByParallelSubspaces t k` whenever $k < d$
   (`Int.notCoveredByParallelSubspaces_range_castRealVec`). Combining this with the
   bounded-subset dimension-filling lemma and a one-dimensional arithmetic progression yields
   `Int.exists_finset_notCoveredByHyperplanes_card_add_le`: for all $d \ge 1$ and $t \ge 1$, there
   exists $K \in \mathbb{N}$ such that for every $n \ge 1$, some finite $A \subseteq \mathbb{Z}^d$
   with $\#A \ge n$ is not covered by $t$ parallel hyperplanes in $\mathbb{R}^d$, while every
   subset $A' \subseteq A$ of size $\#A' \le s$ satisfies $\#(A' + A') \le 2 \#A + K s$.

## Main declarations

* `Set.IsCoveredByParallelSubspaces`, `Set.NotCoveredByParallelSubspaces`: parallel subspace
  covering and non-covering predicates in `Fin d → ℝ`.
* `Set.IsCoveredByParallelSubspaces.mono`, `Set.NotCoveredByParallelSubspaces.mono`: joint
  monotonicity in the translate budget, subspace dimension bound, and ambient set.
* `Set.isCoveredByParallelSubspaces_iff_finrank_eq`,
  `Set.notCoveredByParallelSubspaces_iff_forall_finrank_eq`: exact-dimension characterizations for
  `k ≤ d`.
* `Set.isCoveredByParallelSubspaces_sub_one_iff`,
  `Set.notCoveredByParallelSubspaces_sub_one_iff`: parallel affine hyperplane characterizations
  via nonzero linear functionals for `1 ≤ d` and `k = d - 1`.
* `Set.exists_finset_notCoveredByParallelSubspaces`: bounded-cardinality finite witness extraction
  for `Set.NotCoveredByParallelSubspaces`.
* `Int.castRealVec`, `Int.castRealVec_injective`,
  `Int.notCoveredByParallelSubspaces_range_castRealVec`: additive embedding `ℤ^d →+ ℝ^d` and
  non-covering of the full integer lattice.
* `Int.exists_finset_notCoveredByHyperplanes_card_add_le`: construction of arbitrarily large finite
  subsets of `ℤ^d` avoiding `t` parallel hyperplanes whose bounded-size subsets have sumsets of
  cardinality at most `2 * #A + K * s`.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

private lemma mkQ_eq_zero_iff {d : ℕ} (W : Submodule ℝ (Fin d → ℝ)) {x : Fin d → ℝ} :
    W.mkQ x = 0 ↔ x ∈ W := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

namespace Set

section ParallelSubspaces

/-- A subset `A` of `Fin d → ℝ` is covered by at most `t` parallel subspaces of dimension at most
`k` if there exist a linear subspace `W` with `Module.finrank ℝ W ≤ k` and a finite set `S` of at
most `t` translation vectors such that `A ⊆ S + W`. -/
def IsCoveredByParallelSubspaces {d : ℕ} (t k : ℕ) (A : Set (Fin d → ℝ)) : Prop :=
  ∃ (W : Submodule ℝ (Fin d → ℝ)) (S : Finset (Fin d → ℝ)),
    Module.finrank ℝ W ≤ k ∧ #S ≤ t ∧ A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ))

/-- Definitional unfolding of `Set.IsCoveredByParallelSubspaces`. -/
theorem isCoveredByParallelSubspaces_def {d : ℕ} (t k : ℕ) (A : Set (Fin d → ℝ)) :
    IsCoveredByParallelSubspaces t k A =
      ∃ (W : Submodule ℝ (Fin d → ℝ)) (S : Finset (Fin d → ℝ)),
        Module.finrank ℝ W ≤ k ∧ #S ≤ t ∧
          A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) :=
  rfl

@[simp, grind =]
theorem isCoveredByParallelSubspaces_iff {d t k : ℕ} {A : Set (Fin d → ℝ)} :
    IsCoveredByParallelSubspaces t k A ↔
      ∃ (W : Submodule ℝ (Fin d → ℝ)) (S : Finset (Fin d → ℝ)),
        Module.finrank ℝ W ≤ k ∧ #S ≤ t ∧
          A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) :=
  Iff.rfl

/-- A subset `A` of `Fin d → ℝ` is not covered by any `t` parallel subspaces of dimension at most
`k`; this is the dimension-filling property `P(A; t, k, d)`. -/
def NotCoveredByParallelSubspaces {d : ℕ} (t k : ℕ) (A : Set (Fin d → ℝ)) : Prop :=
  ¬ IsCoveredByParallelSubspaces t k A

/-- Definitional unfolding of `Set.NotCoveredByParallelSubspaces`. -/
theorem notCoveredByParallelSubspaces_def {d : ℕ} (t k : ℕ) (A : Set (Fin d → ℝ)) :
    NotCoveredByParallelSubspaces t k A = ¬ IsCoveredByParallelSubspaces t k A :=
  rfl

@[simp, grind =]
theorem notCoveredByParallelSubspaces_iff {d t k : ℕ} {A : Set (Fin d → ℝ)} :
    NotCoveredByParallelSubspaces t k A ↔ ¬ IsCoveredByParallelSubspaces t k A :=
  Iff.rfl

/-- Universal-quantifier characterization of `Set.NotCoveredByParallelSubspaces`. -/
theorem notCoveredByParallelSubspaces_iff_forall {d t k : ℕ} {A : Set (Fin d → ℝ)} :
    NotCoveredByParallelSubspaces t k A ↔
      ∀ (W : Submodule ℝ (Fin d → ℝ)) (S : Finset (Fin d → ℝ)),
        Module.finrank ℝ W ≤ k → #S ≤ t →
          ¬ A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) := by
  simp only [notCoveredByParallelSubspaces_iff, isCoveredByParallelSubspaces_iff]
  push Not
  rfl

/-- The empty set in `Fin d → ℝ` is covered by `0` translates of the trivial subspace for any
parameters `t` and `k`. -/
theorem IsCoveredByParallelSubspaces.empty {d : ℕ} (t k : ℕ) :
    IsCoveredByParallelSubspaces t k (∅ : Set (Fin d → ℝ)) :=
  ⟨⊥, ∅, by simp, Nat.zero_le t, empty_subset _⟩

/-- With zero allowed translates (`t = 0`), only the empty set is covered by parallel subspaces. -/
theorem isCoveredByParallelSubspaces_zero_left_iff {d k : ℕ} {A : Set (Fin d → ℝ)} :
    IsCoveredByParallelSubspaces 0 k A ↔ A = ∅ := by
  constructor
  · rintro ⟨W, S, _, hS, hA⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    rw [hS0, Finset.coe_empty, empty_add, subset_empty_iff] at hA
    exact hA
  · rintro rfl
    exact IsCoveredByParallelSubspaces.empty 0 k

/-- Covering by parallel `0`-dimensional subspaces is equivalent to lying inside a finite set of
cardinality at most `t`. -/
theorem isCoveredByParallelSubspaces_zero_right_iff {d t : ℕ} {A : Set (Fin d → ℝ)} :
    IsCoveredByParallelSubspaces t 0 A ↔
      ∃ S : Finset (Fin d → ℝ), #S ≤ t ∧ A ⊆ (S : Set (Fin d → ℝ)) := by
  constructor
  · rintro ⟨W, S, hW, hS, hA⟩
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    refine ⟨S, hS, ?_⟩
    simpa [hWbot] using hA
  · rintro ⟨S, hS, hA⟩
    exact ⟨⊥, S, by simp, hS, by simpa using hA⟩

/-- When `d ≤ k` and `1 ≤ t`, every subset of `Fin d → ℝ` is covered by a single translate of the
full ambient space `⊤`. -/
theorem isCoveredByParallelSubspaces_of_le_dim {d t k : ℕ} (hd : d ≤ k) (ht : 1 ≤ t)
    (A : Set (Fin d → ℝ)) : IsCoveredByParallelSubspaces t k A := by
  refine ⟨⊤, {0}, ?_, by simpa using ht, ?_⟩
  · simpa [Module.finrank_fin_fun] using hd
  · intro x _hx
    simp

/-- Joint monotonicity of `Set.IsCoveredByParallelSubspaces`: increasing `t`, increasing `k`, or
shrinking `A` preserves parallel subspace coverings. -/
theorem IsCoveredByParallelSubspaces.mono {d t₁ t₂ k₁ k₂ : ℕ} {A₁ A₂ : Set (Fin d → ℝ)}
    (ht : t₁ ≤ t₂) (hk : k₁ ≤ k₂) (hA : A₁ ⊆ A₂) (h : IsCoveredByParallelSubspaces t₁ k₁ A₂) :
    IsCoveredByParallelSubspaces t₂ k₂ A₁ := by
  obtain ⟨W, S, hW, hS, hcov⟩ := h
  exact ⟨W, S, hW.trans hk, hS.trans ht, hA.trans hcov⟩

/-- Monotonicity of `Set.IsCoveredByParallelSubspaces` in the translate budget `t`. -/
theorem IsCoveredByParallelSubspaces.mono_left {d t₁ t₂ k : ℕ} {A : Set (Fin d → ℝ)}
    (ht : t₁ ≤ t₂) (h : IsCoveredByParallelSubspaces t₁ k A) :
    IsCoveredByParallelSubspaces t₂ k A :=
  h.mono ht le_rfl Subset.rfl

/-- Monotonicity of `Set.IsCoveredByParallelSubspaces` in the dimension bound `k`. -/
theorem IsCoveredByParallelSubspaces.mono_right {d t k₁ k₂ : ℕ} {A : Set (Fin d → ℝ)}
    (hk : k₁ ≤ k₂) (h : IsCoveredByParallelSubspaces t k₁ A) :
    IsCoveredByParallelSubspaces t k₂ A :=
  h.mono le_rfl hk Subset.rfl

/-- Antitonicity of `Set.IsCoveredByParallelSubspaces` under subset inclusion. -/
theorem IsCoveredByParallelSubspaces.mono_subset {d t k : ℕ} {A₁ A₂ : Set (Fin d → ℝ)}
    (hA : A₁ ⊆ A₂) (h : IsCoveredByParallelSubspaces t k A₂) :
    IsCoveredByParallelSubspaces t k A₁ :=
  h.mono le_rfl le_rfl hA

/-- Joint monotonicity of `Set.NotCoveredByParallelSubspaces`: decreasing `t`, decreasing `k`, or
enlarging `A` preserves non-covering by parallel subspaces. -/
theorem NotCoveredByParallelSubspaces.mono {d t₁ t₂ k₁ k₂ : ℕ} {A₁ A₂ : Set (Fin d → ℝ)}
    (ht : t₂ ≤ t₁) (hk : k₂ ≤ k₁) (hA : A₁ ⊆ A₂) (h : NotCoveredByParallelSubspaces t₁ k₁ A₁) :
    NotCoveredByParallelSubspaces t₂ k₂ A₂ :=
  fun hcov ↦ h (hcov.mono ht hk hA)

/-- Antitonicity of `Set.NotCoveredByParallelSubspaces` in the translate budget `t`. -/
theorem NotCoveredByParallelSubspaces.anti_left {d t₁ t₂ k : ℕ} {A : Set (Fin d → ℝ)}
    (ht : t₂ ≤ t₁) (h : NotCoveredByParallelSubspaces t₁ k A) :
    NotCoveredByParallelSubspaces t₂ k A :=
  h.mono ht le_rfl Subset.rfl

/-- Antitonicity of `Set.NotCoveredByParallelSubspaces` in the dimension bound `k`. -/
theorem NotCoveredByParallelSubspaces.anti_right {d t k₁ k₂ : ℕ} {A : Set (Fin d → ℝ)}
    (hk : k₂ ≤ k₁) (h : NotCoveredByParallelSubspaces t k₁ A) :
    NotCoveredByParallelSubspaces t k₂ A :=
  h.mono le_rfl hk Subset.rfl

/-- Monotonicity of `Set.NotCoveredByParallelSubspaces` under subset inclusion. -/
theorem NotCoveredByParallelSubspaces.mono_subset {d t k : ℕ} {A₁ A₂ : Set (Fin d → ℝ)}
    (hA : A₁ ⊆ A₂) (h : NotCoveredByParallelSubspaces t k A₁) :
    NotCoveredByParallelSubspaces t k A₂ :=
  h.mono le_rfl le_rfl hA

private lemma exists_submodule_ge_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) {k : ℕ} (hW : Module.finrank ℝ W ≤ k)
    (hk : k ≤ Module.finrank ℝ V) :
    ∃ W' : Submodule ℝ V, W ≤ W' ∧ Module.finrank ℝ W' = k := by
  induction k with
  | zero => exact ⟨W, le_rfl, Nat.eq_zero_of_le_zero hW⟩
  | succ k ih =>
    rcases Nat.of_le_succ hW with hWk | hWeq
    · obtain ⟨W₀, hWW₀, hW₀⟩ := ih hWk (Nat.le_of_succ_le hk)
      have hne : W₀ ≠ ⊤ := by
        rw [Ne, Submodule.eq_top_iff_finrank_eq]
        omega
      obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W₀ := by
        by_contra htop
        push Not at htop
        exact hne (eq_top_iff.mpr fun v _ ↦ htop v)
      exact ⟨W₀ ⊔ Submodule.span ℝ {v}, hWW₀.trans le_sup_left,
        by rw [Submodule.finrank_sup_span_singleton hv, hW₀]⟩
    · exact ⟨W, le_rfl, hWeq⟩

/-- Exact-dimension characterization: when `k ≤ d`, covering `A ⊆ ℝ^d` by at most `t` parallel
subspaces of dimension at most `k` is equivalent to covering `A` by at most `t` parallel subspaces
of dimension *equal* to `k`. -/
theorem isCoveredByParallelSubspaces_iff_finrank_eq {d t k : ℕ} (hk : k ≤ d)
    {A : Set (Fin d → ℝ)} :
    IsCoveredByParallelSubspaces t k A ↔
      ∃ (W : Submodule ℝ (Fin d → ℝ)) (S : Finset (Fin d → ℝ)),
        Module.finrank ℝ W = k ∧ #S ≤ t ∧
          A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) := by
  constructor
  · rintro ⟨W, S, hW, hS, hA⟩
    have hk' : k ≤ Module.finrank ℝ (Fin d → ℝ) := by simpa [Module.finrank_fin_fun] using hk
    obtain ⟨W', hWW', hW'dim⟩ := exists_submodule_ge_finrank_eq W hW hk'
    refine ⟨W', S, hW'dim, hS, hA.trans ?_⟩
    exact add_subset_add_left hWW'
  · rintro ⟨W, S, hW, hS, hA⟩
    exact ⟨W, S, hW.le, hS, hA⟩

/-- Exact-dimension characterization of `Set.NotCoveredByParallelSubspaces` when `k ≤ d`. -/
theorem notCoveredByParallelSubspaces_iff_forall_finrank_eq {d t k : ℕ} (hk : k ≤ d)
    {A : Set (Fin d → ℝ)} :
    NotCoveredByParallelSubspaces t k A ↔
      ∀ (W : Submodule ℝ (Fin d → ℝ)) (S : Finset (Fin d → ℝ)),
        Module.finrank ℝ W = k → #S ≤ t →
          ¬ A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) := by
  rw [notCoveredByParallelSubspaces_iff, isCoveredByParallelSubspaces_iff_finrank_eq hk]
  push Not
  rfl

/-- Parallel affine hyperplane characterization: for `1 ≤ d`, a subset `A` of `Fin d → ℝ` is
covered by at most `t` parallel subspaces of dimension at most `d - 1` if and only if there exist a
nonzero linear functional `f : (Fin d → ℝ) →ₗ[ℝ] ℝ` and a finite set `C ⊆ ℝ` of cardinality at
most `t` such that `f x ∈ C` for every `x ∈ A`. -/
theorem isCoveredByParallelSubspaces_sub_one_iff {d t : ℕ} (hd : 1 ≤ d) {A : Set (Fin d → ℝ)} :
    IsCoveredByParallelSubspaces t (d - 1) A ↔
      ∃ f : (Fin d → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ C : Finset ℝ, #C ≤ t ∧ ∀ x ∈ A, f x ∈ C := by
  classical
  constructor
  · intro hcov
    obtain ⟨W, S, hWdim, hScard, hA⟩ :=
      (isCoveredByParallelSubspaces_iff_finrank_eq (Nat.sub_le d 1)).mp hcov
    have hQdim : Module.finrank ℝ ((Fin d → ℝ) ⧸ W) = Module.finrank ℝ ℝ := by
      have hsum := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_fin_fun, hWdim] at hsum
      rw [Module.finrank_self]
      omega
    let e : ((Fin d → ℝ) ⧸ W) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ hQdim
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := e.toLinearMap.comp W.mkQ
    have hf0 : f ≠ 0 := by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W (e.symm 1)
      intro hzero
      have hfv : f v = 0 := by simp [hzero]
      have hfv1 : f v = 1 := by simp [f, hv]
      exact one_ne_zero (hfv1.symm.trans hfv)
    refine ⟨f, hf0, S.image f, Finset.card_image_le.trans hScard, ?_⟩
    intro x hx
    obtain ⟨s, hs, w, hw, rfl⟩ := mem_add.mp (hA hx)
    have hfw : f w = 0 := by simp [f, (mkQ_eq_zero_iff W).mpr hw]
    rw [map_add, hfw, add_zero]
    exact Finset.mem_image_of_mem f hs
  · rintro ⟨f, hf0, C, hCcard, hAC⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin d → ℝ, f v₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (LinearMap.ext h)
    let u : Fin d → ℝ := (f v₀)⁻¹ • v₀
    have hfu : f u = 1 := by
      simp [u, inv_mul_cancel₀ hv₀]
    have hsurj : Function.Surjective f := fun r ↦
      ⟨r • u, by simp [hfu]⟩
    have hker : Module.finrank ℝ (LinearMap.ker f) ≤ d - 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at hrk
      omega
    let S : Finset (Fin d → ℝ) := C.image fun c : ℝ ↦ c • u
    refine ⟨LinearMap.ker f, S, hker, Finset.card_image_le.trans hCcard, ?_⟩
    intro x hx
    have hfx : f x ∈ C := hAC x hx
    have hs : f x • u ∈ (S : Set (Fin d → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hfx)
    have hw : x - f x • u ∈ LinearMap.ker f := by
      simp [LinearMap.mem_ker, hfu]
    simpa [add_sub_cancel] using add_mem_add hs hw

/-- Negated parallel affine hyperplane characterization: for `1 ≤ d`, `A ⊆ ℝ^d` satisfies
`Set.NotCoveredByParallelSubspaces t (d - 1) A` if and only if for every nonzero linear functional
`f : (Fin d → ℝ) →ₗ[ℝ] ℝ` and every finite set `C ⊆ ℝ` of size `#C ≤ t`, some `x ∈ A` satisfies
`f x ∉ C`. -/
theorem notCoveredByParallelSubspaces_sub_one_iff {d t : ℕ} (hd : 1 ≤ d)
    {A : Set (Fin d → ℝ)} :
    NotCoveredByParallelSubspaces t (d - 1) A ↔
      ∀ f : (Fin d → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 → ∀ C : Finset ℝ, #C ≤ t → ∃ x ∈ A, f x ∉ C := by
  rw [notCoveredByParallelSubspaces_iff, isCoveredByParallelSubspaces_sub_one_iff hd]
  push Not
  rfl

end ParallelSubspaces

section DimensionFilling

private lemma inter_add_submodule_subset {d : ℕ} (H₁ H₂ : Submodule ℝ (Fin d → ℝ))
    (S₁ S₂ : Finset (Fin d → ℝ)) :
    ∃ S : Finset (Fin d → ℝ),
      #S ≤ #S₁ * #S₂ ∧
        ((S₁ : Set (Fin d → ℝ)) + (H₁ : Set (Fin d → ℝ))) ∩
            ((S₂ : Set (Fin d → ℝ)) + (H₂ : Set (Fin d → ℝ))) ⊆
          (S : Set (Fin d → ℝ)) + ((H₁ ⊓ H₂ : Submodule ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  classical
  let pick : (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ := fun p ↦
    if h : ∃ x : Fin d → ℝ, x - p.1 ∈ H₁ ∧ x - p.2 ∈ H₂ then h.choose else 0
  let S : Finset (Fin d → ℝ) := (S₁ ×ˢ S₂).image pick
  refine ⟨S, Finset.card_image_le.trans (Finset.card_product S₁ S₂).le, ?_⟩
  rintro y ⟨hy₁, hy₂⟩
  obtain ⟨s₁, hs₁, h₁, hh₁, rfl⟩ := mem_add.mp hy₁
  obtain ⟨s₂, hs₂, h₂, hh₂, heq⟩ := mem_add.mp hy₂
  have hex : ∃ x : Fin d → ℝ, x - s₁ ∈ H₁ ∧ x - s₂ ∈ H₂ :=
    ⟨s₁ + h₁, by simpa using hh₁, by simpa [← heq] using hh₂⟩
  have hmemS : pick (s₁, s₂) ∈ (S : Set (Fin d → ℝ)) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_product.mpr ⟨hs₁, hs₂⟩))
  have hspec : pick (s₁, s₂) - s₁ ∈ H₁ ∧ pick (s₁, s₂) - s₂ ∈ H₂ := by
    dsimp only [pick]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hdiff₁ : s₁ + h₁ - pick (s₁, s₂) ∈ H₁ := by
    rw [← sub_sub_sub_cancel_right (s₁ + h₁) (pick (s₁, s₂)) s₁]
    exact H₁.sub_mem (by simpa using hh₁) hspec.1
  have hdiff₂ : s₁ + h₁ - pick (s₁, s₂) ∈ H₂ := by
    rw [← sub_sub_sub_cancel_right (s₁ + h₁) (pick (s₁, s₂)) s₂]
    exact H₂.sub_mem (by simpa [← heq] using hh₂) hspec.2
  have hinf : s₁ + h₁ - pick (s₁, s₂) ∈ (H₁ ⊓ H₂ : Submodule ℝ (Fin d → ℝ)) :=
    Submodule.mem_inf.mpr ⟨hdiff₁, hdiff₂⟩
  simpa [add_sub_cancel] using add_mem_add hmemS hinf

private lemma finrank_inf_le_of_ne {d k₀ : ℕ} {H₁ H₂ : Submodule ℝ (Fin d → ℝ)}
    (hH₁ : Module.finrank ℝ H₁ = k₀ + 1) (hH₂ : Module.finrank ℝ H₂ = k₀ + 1) (hne : H₁ ≠ H₂) :
    Module.finrank ℝ (H₁ ⊓ H₂ : Submodule ℝ (Fin d → ℝ)) ≤ k₀ := by
  by_cases hle : H₁ ⊓ H₂ = H₁
  · have hlt : H₁ ⊓ H₂ < H₂ :=
      lt_of_le_of_ne inf_le_right fun h₂ ↦ hne (hle.symm.trans h₂)
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · have hlt : H₁ ⊓ H₂ < H₁ := lt_of_le_of_ne inf_le_left hle
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    omega

private lemma exists_finset_quotient_subset_card_eq {d t : ℕ} {A : Set (Fin d → ℝ)}
    {W : Submodule ℝ (Fin d → ℝ)}
    (hnot : ¬ ∃ S : Finset (Fin d → ℝ),
      #S ≤ t ∧ A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ))) :
    ∀ m ≤ t + 1, ∃ Z : Finset ((Fin d → ℝ) ⧸ W),
      (Z : Set ((Fin d → ℝ) ⧸ W)) ⊆ W.mkQ '' A ∧ #Z = m := by
  classical
  intro m hm
  induction m with
  | zero => exact ⟨∅, by simp, Finset.card_empty⟩
  | succ m ih =>
    obtain ⟨Z₀, hZ₀sub, hZ₀card⟩ := ih (Nat.le_of_succ_le hm)
    have hnotSub : ¬ W.mkQ '' A ⊆ (Z₀ : Set ((Fin d → ℝ) ⧸ W)) := by
      intro hcov
      let liftQ : (Fin d → ℝ) ⧸ W → Fin d → ℝ := fun q ↦
        if h : q ∈ W.mkQ '' A then h.choose else 0
      refine hnot ⟨Z₀.image liftQ, ?_, ?_⟩
      · exact Finset.card_image_le.trans (hZ₀card.le.trans (Nat.le_of_succ_le_succ hm))
      · intro a ha
        have hqa : W.mkQ a ∈ (Z₀ : Set ((Fin d → ℝ) ⧸ W)) := hcov (mem_image_of_mem W.mkQ ha)
        have hex : W.mkQ a ∈ W.mkQ '' A := mem_image_of_mem W.mkQ ha
        have hmemS :
            liftQ (W.mkQ a) ∈ ((Z₀.image liftQ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem liftQ (Finset.mem_coe.mp hqa))
        have hmk : W.mkQ (liftQ (W.mkQ a)) = W.mkQ a := by
          dsimp only [liftQ]
          rw [dite_eq_left hex]
          exact hex.choose_spec.2
        have hw : a - liftQ (W.mkQ a) ∈ W := by
          rw [← mkQ_eq_zero_iff W, map_sub, hmk, sub_self]
        simpa [add_sub_cancel] using add_mem_add hmemS hw
    obtain ⟨q, hqA, hqZ₀⟩ := not_subset.mp hnotSub
    refine ⟨insert q Z₀, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hqA hZ₀sub
    · rw [Finset.card_insert_of_notMem (Finset.mem_coe.not.mp hqZ₀), hZ₀card]

private lemma exists_finset_subset_not_covered_by_subspace {d t : ℕ} {A : Set (Fin d → ℝ)}
    {W : Submodule ℝ (Fin d → ℝ)}
    (hnot : ¬ ∃ S : Finset (Fin d → ℝ),
      #S ≤ t ∧ A ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ))) :
    ∃ Y : Finset (Fin d → ℝ),
      (Y : Set (Fin d → ℝ)) ⊆ A ∧ #Y ≤ t + 1 ∧
        ∀ S : Finset (Fin d → ℝ), #S ≤ t →
          ¬ (Y : Set (Fin d → ℝ)) ⊆ (S : Set (Fin d → ℝ)) + (W : Set (Fin d → ℝ)) := by
  classical
  obtain ⟨Z, hZsub, hZcard⟩ := exists_finset_quotient_subset_card_eq hnot (t + 1) le_rfl
  let liftQ : (Fin d → ℝ) ⧸ W → Fin d → ℝ := fun q ↦
    if h : q ∈ W.mkQ '' A then h.choose else 0
  let Y : Finset (Fin d → ℝ) := Z.image liftQ
  refine ⟨Y, ?_, Finset.card_image_le.trans hZcard.le, ?_⟩
  · intro y hy
    obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hqA : q ∈ W.mkQ '' A := hZsub hqZ
    dsimp only [liftQ]
    rw [dite_eq_left hqA]
    exact hqA.choose_spec.1
  · intro S hScard hYcov
    have hZcov : Z ⊆ S.image W.mkQ := by
      intro q hqZ
      have hqA : q ∈ W.mkQ '' A := hZsub hqZ
      have hyY : liftQ q ∈ (Y : Set (Fin d → ℝ)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem liftQ hqZ)
      obtain ⟨s, hsS, w, hwW, hsw⟩ := mem_add.mp (hYcov hyY)
      have hqeq : W.mkQ (liftQ q) = q := by
        dsimp only [liftQ]
        rw [dite_eq_left hqA]
        exact hqA.choose_spec.2
      have hqw : W.mkQ w = 0 := (mkQ_eq_zero_iff W).mpr hwW
      have hqs : W.mkQ s = q := by
        calc
          W.mkQ s = W.mkQ s + W.mkQ w := by rw [hqw, add_zero]
          _ = W.mkQ (s + w) := (map_add W.mkQ s w).symm
          _ = W.mkQ (liftQ q) := by rw [hsw]
          _ = q := hqeq
      exact hqs ▸ Finset.mem_image_of_mem W.mkQ hsS
    have hcard : t + 1 ≤ t :=
      hZcard ▸ (Finset.card_le_card hZcov).trans (Finset.card_image_le.trans hScard)
    omega

/-- **Bounded-subset dimension-filling lemma**: for every `1 ≤ t` and `k < d`, there exist
constants `C` and `T` (`1 ≤ T`) depending only on `(d, t, k)` such that every (possibly infinite)
set `A ⊆ ℝ^d` satisfying `Set.NotCoveredByParallelSubspaces T k A` contains a finite subset
`X ⊆ A` of cardinality `#X ≤ C` satisfying `Set.NotCoveredByParallelSubspaces t k X`. -/
theorem exists_finset_notCoveredByParallelSubspaces {d t k : ℕ} (ht : 1 ≤ t) (hk : k < d) :
    ∃ C T : ℕ, 1 ≤ T ∧ ∀ A : Set (Fin d → ℝ),
      NotCoveredByParallelSubspaces T k A →
        ∃ X : Finset (Fin d → ℝ),
          (X : Set (Fin d → ℝ)) ⊆ A ∧ #X ≤ C ∧
            NotCoveredByParallelSubspaces t k (X : Set (Fin d → ℝ)) := by
  classical
  induction k generalizing t with
  | zero =>
    refine ⟨t + 1, t, ht, fun A hA ↦ ?_⟩
    have hnot : ¬ ∃ S : Finset (Fin d → ℝ),
        #S ≤ t ∧ A ⊆ (S : Set (Fin d → ℝ)) + ((⊥ : Submodule ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
      fun ⟨S, hS, hcov⟩ ↦ hA ⟨⊥, S, by simp, hS, hcov⟩
    obtain ⟨Y, hYA, hYcard, hYnot⟩ := exists_finset_subset_not_covered_by_subspace hnot
    refine ⟨Y, hYA, hYcard, ?_⟩
    rw [notCoveredByParallelSubspaces_iff_forall]
    intro W S hW hS
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    subst hWbot
    exact hYnot S hS
  | succ k₀ ih =>
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
    obtain ⟨C₀, T₀, _hT₀, hIH⟩ := ih ht2 (Nat.lt_of_succ_lt hk)
    refine ⟨C₀ + (t + 1), max T₀ t, le_trans ht (le_max_right T₀ t), fun A hA ↦ ?_⟩
    have hA₀ : NotCoveredByParallelSubspaces T₀ k₀ A :=
      hA.mono (le_max_left T₀ t) (Nat.le_succ k₀) Subset.rfl
    obtain ⟨X₀, hX₀A, hX₀card, hX₀not⟩ := hIH A hA₀
    by_cases hcov : IsCoveredByParallelSubspaces t (k₀ + 1) (X₀ : Set (Fin d → ℝ))
    · obtain ⟨H, S_H, hHdim, hSHcard, hX₀H⟩ :=
        (isCoveredByParallelSubspaces_iff_finrank_eq hk.le).mp hcov
      have hAnotH : ¬ ∃ S : Finset (Fin d → ℝ),
          #S ≤ t ∧ A ⊆ (S : Set (Fin d → ℝ)) + (H : Set (Fin d → ℝ)) := by
        rintro ⟨S, hScard, hAH⟩
        exact hA.anti_left (le_max_right T₀ t) ⟨H, S, hHdim.le, hScard, hAH⟩
      obtain ⟨Y, hYA, hYcard, hYnot⟩ := exists_finset_subset_not_covered_by_subspace hAnotH
      refine ⟨X₀ ∪ Y, ?_, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact union_subset hX₀A hYA
      · exact (Finset.card_union_le X₀ Y).trans (Nat.add_le_add hX₀card hYcard)
      · rw [notCoveredByParallelSubspaces_iff_forall_finrank_eq hk.le]
        intro H' S' hH'dim hS'card hXYcov
        by_cases hHH' : H' = H
        · subst hHH'
          have hYsub : (Y : Set (Fin d → ℝ)) ⊆ (X₀ ∪ Y : Finset (Fin d → ℝ)) := by
            rw [Finset.coe_union]
            exact subset_union_right
          exact hYnot S' hS'card (hYsub.trans hXYcov)
        · have hX₀sub : (X₀ : Set (Fin d → ℝ)) ⊆ (X₀ ∪ Y : Finset (Fin d → ℝ)) := by
            rw [Finset.coe_union]
            exact subset_union_left
          have hX₀inter : (X₀ : Set (Fin d → ℝ)) ⊆
              ((S_H : Set (Fin d → ℝ)) + (H : Set (Fin d → ℝ))) ∩
                ((S' : Set (Fin d → ℝ)) + (H' : Set (Fin d → ℝ))) :=
            subset_inter hX₀H (hX₀sub.trans hXYcov)
          obtain ⟨S_int, hSint_card, hSint_sub⟩ := inter_add_submodule_subset H H' S_H S'
          have hinf_dim : Module.finrank ℝ (H ⊓ H' : Submodule ℝ (Fin d → ℝ)) ≤ k₀ :=
            finrank_inf_le_of_ne hHdim hH'dim (Ne.symm hHH')
          have hSint_le : #S_int ≤ t ^ 2 := by
            rw [sq]
            exact hSint_card.trans (Nat.mul_le_mul hSHcard hS'card)
          exact hX₀not ⟨H ⊓ H', S_int, hinf_dim, hSint_le, hX₀inter.trans hSint_sub⟩
    · exact ⟨X₀, hX₀A, hX₀card.trans (Nat.le_add_right C₀ (t + 1)), hcov⟩

end DimensionFilling

end Set

namespace Int

/-- Coordinatewise cast from the integer lattice `Fin d → ℤ` into `Fin d → ℝ` as an additive
monoid homomorphism. -/
def castRealVec {d : ℕ} : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun z i := (z i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional evaluation of `Int.castRealVec` on a lattice vector. -/
theorem castRealVec_def {d : ℕ} (z : Fin d → ℤ) :
    castRealVec z = fun i ↦ (z i : ℝ) :=
  rfl

@[simp, grind =]
theorem castRealVec_apply {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    castRealVec z i = (z i : ℝ) :=
  rfl

/-- The coordinatewise cast `Int.castRealVec` from `Fin d → ℤ` to `Fin d → ℝ` is injective. -/
theorem castRealVec_injective {d : ℕ} : Function.Injective (castRealVec (d := d)) := by
  intro x y hxy
  ext i
  exact Int.cast_injective (congr_fun hxy i)

@[simp, grind =]
theorem card_image_castRealVec {d : ℕ} [DecidableEq (Fin d → ℝ)] (A : Finset (Fin d → ℤ)) :
    #(A.image castRealVec) = #A :=
  Finset.card_image_of_injective A castRealVec_injective

/-- For every `k < d` and every `t : ℕ`, the embedded integer lattice `ℤ^d ⊆ ℝ^d` cannot be
covered by `t` parallel subspaces of dimension at most `k`. -/
theorem notCoveredByParallelSubspaces_range_castRealVec {d k : ℕ} (t : ℕ) (hk : k < d) :
    Set.NotCoveredByParallelSubspaces t k (Set.range (castRealVec (d := d))) := by
  classical
  rw [Set.notCoveredByParallelSubspaces_iff_forall]
  intro W S hWdim hScard hcov
  have hWne : W ≠ ⊤ := by
    rw [Ne, Submodule.eq_top_iff_finrank_eq, Module.finrank_fin_fun]
    omega
  have hexBasis : ∃ i : Fin d, Pi.single i (1 : ℝ) ∉ W := by
    by_contra hall
    push Not at hall
    apply hWne
    rw [eq_top_iff]
    intro v _hv
    have hvsum : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hvsum]
    exact W.sum_mem fun i _hi ↦ W.smul_mem (v i) (hall i)
  obtain ⟨i, hiW⟩ := hexBasis
  let g : ℕ → Fin d → ℤ := fun j ↦ j • Pi.single i (1 : ℤ)
  have hcast : ∀ j : ℕ, castRealVec (g j) = (j : ℝ) • Pi.single i (1 : ℝ) := by
    intro j
    ext r
    by_cases hr : r = i <;> simp [g, hr]
  have hinj : Function.Injective fun j : ℕ ↦ W.mkQ (castRealVec (g j)) := by
    intro j₁ j₂ heq
    dsimp only at heq
    have hsub : W.mkQ (castRealVec (g j₁) - castRealVec (g j₂)) = 0 := by
      rw [map_sub, heq, sub_self]
    have hmem : ((j₁ : ℝ) - (j₂ : ℝ)) • Pi.single i (1 : ℝ) ∈ W := by
      rw [sub_smul, ← hcast j₁, ← hcast j₂]
      exact (mkQ_eq_zero_iff W).mp hsub
    by_contra hne
    have hreal_ne : (j₁ : ℝ) - (j₂ : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    exact hiW ((Submodule.smul_mem_iff W hreal_ne).mp hmem)
  have himg_sub : (Finset.range (t + 1)).image (fun j : ℕ ↦ W.mkQ (castRealVec (g j))) ⊆
      S.image W.mkQ := by
    intro q hq
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨s, hsS, w, hwW, hsw⟩ := Set.mem_add.mp (hcov (Set.mem_range_self (g j)))
    have hqw : W.mkQ w = 0 := (mkQ_eq_zero_iff W).mpr hwW
    have hqs : W.mkQ s = W.mkQ (castRealVec (g j)) := by
      calc
        W.mkQ s = W.mkQ s + W.mkQ w := by rw [hqw, add_zero]
        _ = W.mkQ (s + w) := (map_add W.mkQ s w).symm
        _ = W.mkQ (castRealVec (g j)) := by rw [hsw]
    exact hqs ▸ Finset.mem_image_of_mem W.mkQ hsS
  have hcard₁ :
      #((Finset.range (t + 1)).image (fun j : ℕ ↦ W.mkQ (castRealVec (g j)))) = t + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard₂ : t + 1 ≤ t :=
    hcard₁ ▸ (Finset.card_le_card himg_sub).trans (Finset.card_image_le.trans hScard)
  omega

/-- For all `d ≥ 1` and `t ≥ 1`, there exists a constant `K` depending only on `(d, t)` such that
for every `n ≥ 1`, there exists a finite subset `A ⊆ ℤ^d` of cardinality `#A ≥ n` whose real cast
is not covered by any `t` parallel hyperplanes, while every subset `A' ⊆ A` of cardinality
`#A' ≤ s` satisfies `#(A' + A') ≤ 2 * #A + K * s`. -/
theorem exists_finset_notCoveredByHyperplanes_card_add_le {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ A : Finset (Fin d → ℤ),
        n ≤ #A ∧
          Set.NotCoveredByParallelSubspaces t (d - 1)
            (castRealVec '' (A : Set (Fin d → ℤ))) ∧
          ∀ (s : ℕ), ∀ A' ⊆ A, #A' ≤ s → #(A' + A') ≤ 2 * #A + K * s := by
  classical
  have hk : d - 1 < d := by omega
  obtain ⟨C, T, _hT, hfill⟩ := Set.exists_finset_notCoveredByParallelSubspaces ht hk
  obtain ⟨X, hXrange, hXcard, hXnot⟩ :=
    hfill (Set.range (castRealVec (d := d))) (notCoveredByParallelSubspaces_range_castRealVec T hk)
  let pull : (Fin d → ℝ) → Fin d → ℤ := fun x ↦
    if h : x ∈ Set.range (castRealVec (d := d)) then h.choose else 0
  let A₀ : Finset (Fin d → ℤ) := X.image pull
  have hA₀card : #A₀ ≤ C := Finset.card_image_le.trans hXcard
  have hA₀img : castRealVec '' (A₀ : Set (Fin d → ℤ)) = (X : Set (Fin d → ℝ)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hyX, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      have hyR : y ∈ Set.range (castRealVec (d := d)) := hXrange hyX
      have heq : castRealVec (pull y) = y := by
        dsimp only [pull]
        rw [dite_eq_left hyR]
        exact hyR.choose_spec
      rw [heq]
      exact Finset.mem_coe.mpr hyX
    · intro hxX
      have hxR : x ∈ Set.range (castRealVec (d := d)) := hXrange hxX
      refine ⟨pull x, Finset.mem_coe.mpr (Finset.mem_image_of_mem pull hxX), ?_⟩
      dsimp only [pull]
      rw [dite_eq_left hxR]
      exact hxR.choose_spec
  have hA₀not : Set.NotCoveredByParallelSubspaces t (d - 1)
      (castRealVec '' (A₀ : Set (Fin d → ℤ))) := hA₀img.symm ▸ hXnot
  refine ⟨C, fun n _hn ↦ ?_⟩
  let v : ℕ → Fin d → ℤ := fun j _ ↦ (j : ℤ)
  have hvinj : Function.Injective v := by
    intro j₁ j₂ heq
    have hi₀ := congr_fun heq ⟨0, hd⟩
    exact Nat.cast_injective hi₀
  let P : Finset (Fin d → ℤ) := (Finset.range n).image v
  have hPcard : #P = n := by
    rw [Finset.card_image_of_injective _ hvinj, Finset.card_range]
  let A : Finset (Fin d → ℤ) := P ∪ A₀
  have hnA : n ≤ #A := hPcard ▸ Finset.card_le_card Finset.subset_union_left
  refine ⟨A, hnA, ?_, ?_⟩
  · refine hA₀not.mono_subset (Set.image_mono ?_)
    exact Finset.coe_subset.mpr Finset.subset_union_right
  · intro s A' hA'sub hA'card
    have hadd_sub : A' + A' ⊆ (P + P) ∪ (A₀ + A') := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_union.mp (hA'sub ha) with haP | ha₀
      · rcases Finset.mem_union.mp (hA'sub hb) with hbP | hb₀
        · exact Finset.mem_union_left _ (Finset.add_mem_add haP hbP)
        · rw [add_comm a b]
          exact Finset.mem_union_right _ (Finset.add_mem_add hb₀ ha)
      · exact Finset.mem_union_right _ (Finset.add_mem_add ha₀ hb)
    have hPP_sub : P + P ⊆ (Finset.range (2 * n)).image v := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
      have hvadd : v j₁ + v j₂ = v (j₁ + j₂) := by
        ext i
        simp [v]
      rw [hvadd]
      refine Finset.mem_image_of_mem v (Finset.mem_range.mpr ?_)
      have hj₁' : j₁ < n := Finset.mem_range.mp hj₁
      have hj₂' : j₂ < n := Finset.mem_range.mp hj₂
      omega
    have hPP_card : #(P + P) ≤ 2 * #A := by
      calc
        #(P + P) ≤ #((Finset.range (2 * n)).image v) := Finset.card_le_card hPP_sub
        _ ≤ #(Finset.range (2 * n)) := Finset.card_image_le
        _ = 2 * n := Finset.card_range (2 * n)
        _ ≤ 2 * #A := Nat.mul_le_mul_left 2 hnA
    have hA₀A'_card : #(A₀ + A') ≤ C * s :=
      (Finset.card_add_le).trans (Nat.mul_le_mul hA₀card hA'card)
    calc
      #(A' + A') ≤ #((P + P) ∪ (A₀ + A')) := Finset.card_le_card hadd_sub
      _ ≤ #(P + P) + #(A₀ + A') := Finset.card_union_le _ _
      _ ≤ 2 * #A + C * s := Nat.add_le_add hPP_card hA₀A'_card

end Int
