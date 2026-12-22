module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Cubical Cochain Complex and Stokes Adjointness on Planar Grids

This module develops finite-dimensional formal-adjoint kernel, range, and orthogonal rank–nullity
identities over linearly ordered rings and fields, discrete subtype and `Fin` interval telescoping
identities, and the cubical chain and cochain operators on active subsets of finite rectangular
planar grids `Fin (M + 1) × Fin (N + 1)`.

## Main declarations

- `Combinatorics.Grid.ker_comp_eq_of_adjoint`, `Combinatorics.Grid.ker_comp_symm_eq_of_adjoint`,
  `Combinatorics.Grid.finrank_range_add_finrank_ker_of_adjoint`,
  `Combinatorics.Grid.range_comp_eq_of_adjoint`: kernel, orthogonal rank–nullity, and range
  identities for formally adjoint linear maps on finite function spaces.
- `Combinatorics.Grid.sum_subtype_finset_eq_univ`, `Combinatorics.Grid.sum_subtype_ite_eq`,
  `Combinatorics.Grid.sum_ite_castSucc_eq`, `Combinatorics.Grid.sum_ite_succ_eq`,
  `Combinatorics.Grid.sum_ite_castSucc_last`, `Combinatorics.Grid.sum_ite_succ_zero`,
  `Combinatorics.Grid.sum_le_fin_succ_sub_castSucc`,
  `Combinatorics.Grid.sum_prefix_castSucc_sub_succ`: zero-outside-support subtype sum reductions
  and discrete `Fin` interval telescoping identities.
- `Combinatorics.Grid.IsGridAdj4`, `Combinatorics.Grid.gridHorizAdj`,
  `Combinatorics.Grid.gridVertAdj`, `Combinatorics.Grid.gridSquares`,
  `Combinatorics.Grid.IsIncidentGridSquare`: four-neighbor unit-step grid adjacency, active
  horizontal and vertical edges, active `2 × 2` squares, and cell-square incidence.
- `Combinatorics.Grid.gridGrad`, `Combinatorics.Grid.gridCurl`,
  `Combinatorics.Grid.gridBound1`, `Combinatorics.Grid.gridBound2`: discrete gradient `d₀`,
  discrete curl `d₁`, and formal adjoint boundary operators `∂₁, ∂₂` over a ring `R`.
- `Combinatorics.Grid.kerGridGradEquiv`, `Combinatorics.Grid.finrank_ker_gridGrad`,
  `Combinatorics.Grid.surjective_gridCurl`, `Combinatorics.Grid.gridBound1_adjoint`,
  `Combinatorics.Grid.gridBound2_adjoint`, `Combinatorics.Grid.gridBound1_comp_gridBound2`:
  degree-zero cohomology isomorphism on four-connected active sets, surjectivity of discrete curl,
  formal Stokes adjointness, and chain boundary vanishing `∂₁ ∘ ∂₂ = 0`.
-/

@[expose] public section

namespace Combinatorics.Grid

section AdjointAndTelescoping

/-- For formally adjoint linear maps $T : (\iota_1 \to K) \to_K (\iota_2 \to K)$ and
$S : (\iota_2 \to K) \to_K (\iota_1 \to K)$ over a linearly ordered strict ordered ring $K$,
$\ker(S \circ T) = \ker T$. -/
lemma ker_comp_eq_of_adjoint {K ι₁ ι₂ : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι₁] [Fintype ι₂] (T : (ι₁ → K) →ₗ[K] (ι₂ → K)) (S : (ι₂ → K) →ₗ[K] (ι₁ → K))
    (hadj : ∀ (x : ι₁ → K) (y : ι₂ → K), ∑ j : ι₂, T x j * y j = ∑ i : ι₁, x i * S y i) :
    LinearMap.ker (S.comp T) = LinearMap.ker T := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  refine ⟨fun hST ↦ funext fun j ↦ ?_, fun hT ↦ by rw [hT, map_zero]⟩
  have hsq : ∑ b : ι₂, T x b * T x b = 0 := by rw [hadj x (T x), hST]; simp
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun b _ ↦ mul_self_nonneg (T x b)).mp hsq j (Finset.mem_univ j))

/-- For formally adjoint linear maps $T : (\iota_1 \to K) \to_K (\iota_2 \to K)$ and
$S : (\iota_2 \to K) \to_K (\iota_1 \to K)$ over a linearly ordered strict ordered commutative
ring $K$, $\ker(T \circ S) = \ker S$. -/
lemma ker_comp_symm_eq_of_adjoint {K ι₁ ι₂ : Type*}
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι₁] [Fintype ι₂]
    (T : (ι₁ → K) →ₗ[K] (ι₂ → K)) (S : (ι₂ → K) →ₗ[K] (ι₁ → K))
    (hadj : ∀ (x : ι₁ → K) (y : ι₂ → K), ∑ j : ι₂, T x j * y j = ∑ i : ι₁, x i * S y i) :
    LinearMap.ker (T.comp S) = LinearMap.ker S :=
  ker_comp_eq_of_adjoint S T fun y x ↦ by simp_rw [mul_comm (S y _), ← hadj x y, mul_comm]

/-- Orthogonal rank–nullity for formally adjoint linear maps $T : (\iota_1 \to K) \to_K (\iota_2
\to K)$ and $S : (\iota_2 \to K) \to_K (\iota_1 \to K)$ over a linearly ordered field $K$:
$\dim_K(\mathrm{im}\,T) + \dim_K(\ker S) = |\iota_2|$. -/
theorem finrank_range_add_finrank_ker_of_adjoint {K ι₁ ι₂ : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι₁] [Fintype ι₂]
    (T : (ι₁ → K) →ₗ[K] (ι₂ → K)) (S : (ι₂ → K) →ₗ[K] (ι₁ → K))
    (hadj : ∀ (x : ι₁ → K) (y : ι₂ → K), ∑ j : ι₂, T x j * y j = ∑ i : ι₁, x i * S y i) :
    Module.finrank K (LinearMap.range T) + Module.finrank K (LinearMap.ker S) =
      Fintype.card ι₂ := by
  have hrnT := LinearMap.finrank_range_add_finrank_ker T
  have hrnS := LinearMap.finrank_range_add_finrank_ker S
  have hrnST := LinearMap.finrank_range_add_finrank_ker (S.comp T)
  have hrnTS := LinearMap.finrank_range_add_finrank_ker (T.comp S)
  rw [ker_comp_eq_of_adjoint T S hadj] at hrnST
  rw [ker_comp_symm_eq_of_adjoint T S hadj, Module.finrank_pi] at hrnTS
  rw [Module.finrank_pi] at hrnS
  have hle1 := Submodule.finrank_mono (LinearMap.range_comp_le_range T S)
  have hle2 := Submodule.finrank_mono (LinearMap.range_comp_le_range S T)
  omega

/-- For formally adjoint linear maps $T$ and $S$ on finite function spaces over a linearly ordered
field $K$, $\mathrm{im}(T \circ S) = \mathrm{im}\,T$. -/
lemma range_comp_eq_of_adjoint {K ι₁ ι₂ : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι₁] [Fintype ι₂]
    (T : (ι₁ → K) →ₗ[K] (ι₂ → K)) (S : (ι₂ → K) →ₗ[K] (ι₁ → K))
    (hadj : ∀ (x : ι₁ → K) (y : ι₂ → K), ∑ j : ι₂, T x j * y j = ∑ i : ι₁, x i * S y i) :
    LinearMap.range (T.comp S) = LinearMap.range T := by
  apply Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range S T)
  have hrnTS := LinearMap.finrank_range_add_finrank_ker (T.comp S)
  have hadjTS := finrank_range_add_finrank_ker_of_adjoint T S hadj
  rw [ker_comp_symm_eq_of_adjoint T S hadj, Module.finrank_pi] at hrnTS
  omega

/-- Summing $g : \alpha \to R$ over a finite subset $s \subseteq \alpha$ of a finite type $\alpha$
equals the sum over $\alpha$ whenever $g$ vanishes outside $s$. -/
lemma sum_subtype_finset_eq_univ {α R : Type*} [Fintype α] [AddCommMonoid R] (s : Finset α)
    (g : α → R) (hg : ∀ x ∉ s, g x = 0) :
    ∑ x : s, g x.val = ∑ x : α, g x := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach s g]
  exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ hg x hx

/-- Indicator sum over a finite subtype $s \subseteq \alpha$ isolates $\langle a, h_a \rangle$. -/
lemma sum_subtype_ite_eq {α R : Type*} [DecidableEq α] [AddCommMonoid R] {s : Finset α}
    (a : α) (ha : a ∈ s) (f : s → R) :
    (∑ x : s, if a = x.val then f x else 0) = f ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro x _ hne; split_ifs with h; · exact (hne (Subtype.ext h.symm)).elim
    · rfl
  · simp

/-- Indicator sum over `b : Fin K` at `b.castSucc = i.castSucc` equals `f i`. -/
lemma sum_ite_castSucc_eq {R : Type*} [AddCommMonoid R] {K : ℕ} (f : Fin K → R) (i : Fin K) :
    (∑ b : Fin K, if b.castSucc = i.castSucc then f b else 0) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hne; split_ifs with h; · exact (hne (Fin.castSucc_injective K h)).elim
    · rfl
  · simp

/-- Indicator sum over `b : Fin K` at `b.succ = i.succ` equals `f i`. -/
lemma sum_ite_succ_eq {R : Type*} [AddCommMonoid R] {K : ℕ} (f : Fin K → R) (i : Fin K) :
    (∑ b : Fin K, if b.succ = i.succ then f b else 0) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hne; split_ifs with h; · exact (hne (Fin.succ_injective K h)).elim
    · rfl
  · simp

/-- Indicator sum over `b : Fin K` at `b.castSucc = Fin.last K` vanishes. -/
lemma sum_ite_castSucc_last {R : Type*} [AddCommMonoid R] {K : ℕ} (f : Fin K → R) :
    (∑ b : Fin K, if b.castSucc = Fin.last K then f b else 0) = 0 :=
  by simp [(Fin.castSucc_lt_last _).ne]

/-- Indicator sum over `b : Fin K` at `b.succ = 0` vanishes. -/
lemma sum_ite_succ_zero {R : Type*} [AddCommMonoid R] {K : ℕ} (f : Fin K → R) :
    (∑ b : Fin K, if b.succ = 0 then f b else 0) = 0 :=
  by simp [Fin.succ_ne_zero]

/-- Prefix telescoping identity on `Fin (K + 1)` for discrete first differences with values in an
additive commutative group `R`. -/
lemma sum_le_fin_succ_sub_castSucc {R : Type*} [AddCommGroup R] {K : ℕ} (v : Fin K → R)
    (m : Fin (K + 1)) :
    ∑ r ∈ Finset.univ.filter (· ≤ m),
      ∑ b : Fin K, ((if b.succ = r then v b else 0) - (if b.castSucc = r then v b else 0)) =
      -∑ b : Fin K, if b.castSucc = m then v b else 0 := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *
  all_goals first | (exfalso; omega) | abel

/-- One-dimensional zero-sum discrete antiderivative identity on `Fin (N + 1)`: when `0 < N` and
`∑ r, w r = 0` in an additive commutative group `R`, the prefix sums `P(b) = ∑_{r ≤ b} w(r)`
satisfy `∑_{b ∈ Fin N} (1_{b = j} P(b) - 1_{b + 1 = j} P(b)) = w(j)`. -/
lemma sum_prefix_castSucc_sub_succ {R : Type*} [AddCommGroup R] {N : ℕ} (hN : 0 < N)
    (w : Fin (N + 1) → R) (hsum : ∑ r : Fin (N + 1), w r = 0) (j : Fin (N + 1)) :
    ∑ b : Fin N,
      ((if b.castSucc = j then ∑ r ∈ Finset.univ.filter (· ≤ b.castSucc), w r else 0) -
       (if b.succ = j then ∑ r ∈ Finset.univ.filter (· ≤ b.castSucc), w r else 0)) = w j := by
  rw [Finset.sum_sub_distrib]
  by_cases hj : j.val < N
  · let b₁ : Fin N := ⟨j.val, hj⟩
    have hb₁ : j = b₁.castSucc := Fin.ext rfl
    rw [hb₁, sum_ite_castSucc_eq (fun b ↦ ∑ r ∈ Finset.univ.filter (· ≤ b.castSucc), w r) b₁]
    by_cases hj0 : j.val = 0
    · have hj_zero : b₁.castSucc = 0 := Fin.ext hj0
      have hfilt : Finset.univ.filter (· ≤ (0 : Fin (N + 1))) = {0} := by ext r; simp
      rw [hj_zero, sum_ite_succ_zero, sub_zero, hfilt, Finset.sum_singleton, ← hj_zero, ← hb₁]
    · let b₂ : Fin N := ⟨j.val - 1, by omega⟩
      have hb₂ : b₁.castSucc = b₂.succ := Fin.ext (by dsimp [b₁, b₂]; omega)
      have hfilt : Finset.univ.filter (· ≤ b₁.castSucc) =
          insert j (Finset.univ.filter (· ≤ b₂.castSucc)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, Fin.val_castSucc, b₁, b₂]; omega
      have hnm : j ∉ Finset.univ.filter (· ≤ b₂.castSucc) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc, b₂]
        omega
      rw [hfilt, Finset.sum_insert hnm, hb₂,
        sum_ite_succ_eq (fun b ↦ ∑ r ∈ Finset.univ.filter (· ≤ b.castSucc), w r) b₂, ← hb₂, ← hb₁]
      abel
  · have hjN : j = Fin.last N := Fin.ext (by have := j.isLt; dsimp [Fin.last]; omega)
    let b₂ : Fin N := ⟨N - 1, by omega⟩
    have hb₂ : Fin.last N = b₂.succ := Fin.ext (by dsimp [Fin.last, b₂]; omega)
    rw [hjN, sum_ite_castSucc_last]
    rw [hb₂, sum_ite_succ_eq (fun b ↦ ∑ r ∈ Finset.univ.filter (· ≤ b.castSucc), w r) b₂]
    have huniv : insert (Fin.last N) (Finset.univ.filter (· ≤ b₂.castSucc)) = Finset.univ := by
      ext r; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, b₂]; have := r.isLt; omega
    have hnm : Fin.last N ∉ Finset.univ.filter (· ≤ b₂.castSucc) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc,
        Fin.val_last, b₂]; omega
    have htot : w (Fin.last N) + ∑ r ∈ Finset.univ.filter (· ≤ b₂.castSucc), w r = 0 := by
      rw [← Finset.sum_insert hnm, huniv, hsum]
    rw [← hb₂]
    exact eq_of_sub_eq_zero (by rw [zero_sub, sub_eq_add_neg, ← neg_add, add_comm, htot, neg_zero])

end AdjointAndTelescoping

section GridCellsAndAdjacency

/-- Four-neighbor unit-step adjacency on `Fin (M + 1) × Fin (N + 1)`: two cells `p` and `q` are
adjacent iff they share one coordinate and differ by `1` in the other coordinate. -/
def IsGridAdj4 {M N : ℕ} (p q : Fin (M + 1) × Fin (N + 1)) : Prop :=
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
    (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))

/-- Definitional expansion of `Combinatorics.Grid.IsGridAdj4`. -/
lemma isGridAdj4_def {M N : ℕ} (p q : Fin (M + 1) × Fin (N + 1)) :
    IsGridAdj4 p q =
      ((p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
        (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))) := rfl

/-- Characterization of `Combinatorics.Grid.IsGridAdj4`. -/
@[simp, grind =] lemma isGridAdj4_iff {M N : ℕ} {p q : Fin (M + 1) × Fin (N + 1)} :
    IsGridAdj4 p q ↔
      (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
        (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) := Iff.rfl

/-- Four-neighbor grid adjacency `Combinatorics.Grid.IsGridAdj4` is decidable. -/
instance instDecidableIsGridAdj4 {M N : ℕ} (p q : Fin (M + 1) × Fin (N + 1)) :
    Decidable (IsGridAdj4 p q) :=
  inferInstanceAs (Decidable (((p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
    (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)))))

/-- Four-neighbor grid adjacency is symmetric. -/
lemma IsGridAdj4.symm {M N : ℕ} {p q : Fin (M + 1) × Fin (N + 1)} (h : IsGridAdj4 p q) :
    IsGridAdj4 q p := by
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact Or.inl ⟨hy.symm, Or.inr hx⟩
  · exact Or.inl ⟨hy.symm, Or.inl hx⟩
  · exact Or.inr ⟨hx.symm, Or.inr hy⟩
  · exact Or.inr ⟨hx.symm, Or.inl hy⟩

/-- Symmetry equivalence for `Combinatorics.Grid.IsGridAdj4`. -/
lemma isGridAdj4_comm {M N : ℕ} {p q : Fin (M + 1) × Fin (N + 1)} :
    IsGridAdj4 p q ↔ IsGridAdj4 q p := ⟨IsGridAdj4.symm, IsGridAdj4.symm⟩

/-- Four-neighbor grid adjacency is irreflexive. -/
lemma not_isGridAdj4_self {M N : ℕ} (p : Fin (M + 1) × Fin (N + 1)) : ¬ IsGridAdj4 p p := by
  rw [isGridAdj4_iff]; omega

/-- Four-adjacent grid cells are distinct. -/
lemma IsGridAdj4.ne {M N : ℕ} {p q : Fin (M + 1) × Fin (N + 1)} (h : IsGridAdj4 p q) : p ≠ q :=
  fun hpq ↦ not_isGridAdj4_self p (hpq ▸ h)

/-- Consecutive horizontal cells `(i.castSucc, j)` and `(i.succ, j)` are four-adjacent. -/
lemma isGridAdj4_castSucc_succ_fst {M N : ℕ} (i : Fin M) (j : Fin (N + 1)) :
    IsGridAdj4 (i.castSucc, j) (i.succ, j) := Or.inl ⟨rfl, Or.inl rfl⟩

/-- Consecutive vertical cells `(i, j.castSucc)` and `(i, j.succ)` are four-adjacent. -/
lemma isGridAdj4_castSucc_succ_snd {M N : ℕ} (i : Fin (M + 1)) (j : Fin N) :
    IsGridAdj4 (i, j.castSucc) (i, j.succ) := Or.inr ⟨rfl, Or.inl rfl⟩

/-- Concrete positive witness: `(0, 0)` and `(1, 0)` are four-adjacent on `Fin 2 × Fin 2`. -/
lemma isGridAdj4_zero_one_zero :
    IsGridAdj4 ((0 : Fin 2), (0 : Fin 2)) (1, 0) := Or.inl ⟨rfl, Or.inl rfl⟩

/-- Concrete negative witness: `(0, 0)` and `(1, 1)` are not four-adjacent on `Fin 2 × Fin 2`. -/
lemma not_isGridAdj4_zero_one_one :
    ¬ IsGridAdj4 ((0 : Fin 2), (0 : Fin 2)) (1, 1) := by simp [isGridAdj4_iff]

/-- Non-vacuity witness for `Combinatorics.Grid.IsGridAdj4` on distinct cells of `Fin 2 × Fin 2`. -/
lemma exists_ne_isGridAdj4 : ∃ p q : Fin 2 × Fin 2, p ≠ q ∧ IsGridAdj4 p q :=
  ⟨(0, 0), (1, 0), isGridAdj4_zero_one_zero.ne, isGridAdj4_zero_one_zero⟩

/-- Non-tautology witness for `Combinatorics.Grid.IsGridAdj4` on distinct cells of
`Fin 2 × Fin 2`. -/
lemma exists_ne_not_isGridAdj4 : ∃ p q : Fin 2 × Fin 2, p ≠ q ∧ ¬ IsGridAdj4 p q :=
  ⟨(0, 0), (1, 1), by decide, not_isGridAdj4_zero_one_one⟩

/-- Horizontally adjacent active cell pairs `((i, j), (i + 1, j))` inside `A`. -/
def gridHorizAdj {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    Finset (Fin M × Fin (N + 1)) :=
  Finset.univ.filter fun e ↦ (e.1.castSucc, e.2) ∈ A ∧ (e.1.succ, e.2) ∈ A

/-- Definitional expansion of `Combinatorics.Grid.gridHorizAdj`. -/
lemma gridHorizAdj_def {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    gridHorizAdj A =
      Finset.univ.filter fun e ↦ (e.1.castSucc, e.2) ∈ A ∧ (e.1.succ, e.2) ∈ A := rfl

/-- Membership characterization for `Combinatorics.Grid.gridHorizAdj`. -/
@[simp, grind =] lemma mem_gridHorizAdj {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    {e : Fin M × Fin (N + 1)} :
    e ∈ gridHorizAdj A ↔ (e.1.castSucc, e.2) ∈ A ∧ (e.1.succ, e.2) ∈ A := by
  simp [gridHorizAdj_def]

/-- The empty active cell set has no horizontal adjacent pairs. -/
@[simp] lemma gridHorizAdj_empty {M N : ℕ} :
    gridHorizAdj (∅ : Finset (Fin (M + 1) × Fin (N + 1))) = ∅ := by ext e; simp

/-- Vertically adjacent active cell pairs `((i, j), (i, j + 1))` inside `A`. -/
def gridVertAdj {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    Finset (Fin (M + 1) × Fin N) :=
  Finset.univ.filter fun e ↦ (e.1, e.2.castSucc) ∈ A ∧ (e.1, e.2.succ) ∈ A

/-- Definitional expansion of `Combinatorics.Grid.gridVertAdj`. -/
lemma gridVertAdj_def {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    gridVertAdj A =
      Finset.univ.filter fun e ↦ (e.1, e.2.castSucc) ∈ A ∧ (e.1, e.2.succ) ∈ A := rfl

/-- Membership characterization for `Combinatorics.Grid.gridVertAdj`. -/
@[simp, grind =] lemma mem_gridVertAdj {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    {e : Fin (M + 1) × Fin N} :
    e ∈ gridVertAdj A ↔ (e.1, e.2.castSucc) ∈ A ∧ (e.1, e.2.succ) ∈ A := by
  simp [gridVertAdj_def]

/-- The empty active cell set has no vertical adjacent pairs. -/
@[simp] lemma gridVertAdj_empty {M N : ℕ} :
    gridVertAdj (∅ : Finset (Fin (M + 1) × Fin (N + 1))) = ∅ := by ext e; simp

/-- All-active `2 × 2` grid squares `{(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} ⊆ A`. -/
def gridSquares {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    Finset (Fin M × Fin N) :=
  Finset.univ.filter fun q ↦
    (q.1.castSucc, q.2.castSucc) ∈ A ∧ (q.1.succ, q.2.castSucc) ∈ A ∧
      (q.1.castSucc, q.2.succ) ∈ A ∧ (q.1.succ, q.2.succ) ∈ A

/-- Definitional expansion of `Combinatorics.Grid.gridSquares`. -/
lemma gridSquares_def {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    gridSquares A =
      Finset.univ.filter fun q ↦
        (q.1.castSucc, q.2.castSucc) ∈ A ∧ (q.1.succ, q.2.castSucc) ∈ A ∧
          (q.1.castSucc, q.2.succ) ∈ A ∧ (q.1.succ, q.2.succ) ∈ A := rfl

/-- Membership characterization for `Combinatorics.Grid.gridSquares`. -/
@[simp, grind =] lemma mem_gridSquares {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    {q : Fin M × Fin N} :
    q ∈ gridSquares A ↔
      (q.1.castSucc, q.2.castSucc) ∈ A ∧ (q.1.succ, q.2.castSucc) ∈ A ∧
        (q.1.castSucc, q.2.succ) ∈ A ∧ (q.1.succ, q.2.succ) ∈ A := by
  simp [gridSquares_def]

/-- The empty active cell set contains no `2 × 2` squares. -/
@[simp] lemma gridSquares_empty {M N : ℕ} :
    gridSquares (∅ : Finset (Fin (M + 1) × Fin (N + 1))) = ∅ := by ext q; simp

/-- Incidence between a grid cell `p ∈ Fin (M + 1) × Fin (N + 1)` and a `2 × 2` square index
`q ∈ Fin M × Fin N`. -/
def IsIncidentGridSquare {M N : ℕ} (p : Fin (M + 1) × Fin (N + 1)) (q : Fin M × Fin N) : Prop :=
  (p.1 = q.1.castSucc ∨ p.1 = q.1.succ) ∧ (p.2 = q.2.castSucc ∨ p.2 = q.2.succ)

/-- Definitional expansion of `Combinatorics.Grid.IsIncidentGridSquare`. -/
lemma isIncidentGridSquare_def {M N : ℕ} (p : Fin (M + 1) × Fin (N + 1)) (q : Fin M × Fin N) :
    IsIncidentGridSquare p q =
      ((p.1 = q.1.castSucc ∨ p.1 = q.1.succ) ∧ (p.2 = q.2.castSucc ∨ p.2 = q.2.succ)) := rfl

/-- Characterization of `Combinatorics.Grid.IsIncidentGridSquare`. -/
@[simp, grind =] lemma isIncidentGridSquare_iff {M N : ℕ} {p : Fin (M + 1) × Fin (N + 1)}
    {q : Fin M × Fin N} :
    IsIncidentGridSquare p q ↔
      (p.1 = q.1.castSucc ∨ p.1 = q.1.succ) ∧ (p.2 = q.2.castSucc ∨ p.2 = q.2.succ) := Iff.rfl

/-- Cell-square incidence `Combinatorics.Grid.IsIncidentGridSquare` is decidable. -/
instance instDecidableIsIncidentGridSquare {M N : ℕ} (p : Fin (M + 1) × Fin (N + 1))
    (q : Fin M × Fin N) : Decidable (IsIncidentGridSquare p q) :=
  inferInstanceAs (Decidable ((p.1 = q.1.castSucc ∨ p.1 = q.1.succ) ∧
    (p.2 = q.2.castSucc ∨ p.2 = q.2.succ)))

/-- Concrete positive witness: `(0, 0) ∈ Fin 3 × Fin 3` is incident to `(0, 0) ∈ Fin 2 × Fin 2`. -/
lemma isIncidentGridSquare_zero_zero :
    IsIncidentGridSquare ((0 : Fin 3), (0 : Fin 3)) ((0 : Fin 2), (0 : Fin 2)) :=
  ⟨Or.inl rfl, Or.inl rfl⟩

/-- Concrete negative witness: `(2, 0) ∈ Fin 3 × Fin 3` is not incident to
`(0, 0) ∈ Fin 2 × Fin 2`. -/
lemma not_isIncidentGridSquare_two_zero :
    ¬ IsIncidentGridSquare ((2 : Fin 3), (0 : Fin 3)) ((0 : Fin 2), (0 : Fin 2)) := by
  simp [isIncidentGridSquare_iff]

/-- Non-vacuity witness for `Combinatorics.Grid.IsIncidentGridSquare`. -/
lemma exists_isIncidentGridSquare :
    ∃ (p : Fin 3 × Fin 3) (q : Fin 2 × Fin 2), IsIncidentGridSquare p q :=
  ⟨(0, 0), (0, 0), isIncidentGridSquare_zero_zero⟩

/-- Non-tautology witness for `Combinatorics.Grid.IsIncidentGridSquare`. -/
lemma exists_not_isIncidentGridSquare :
    ∃ (p : Fin 3 × Fin 3) (q : Fin 2 × Fin 2), ¬ IsIncidentGridSquare p q :=
  ⟨(2, 0), (0, 0), not_isIncidentGridSquare_two_zero⟩

/-- When `0 < M` and `0 < N`, any two four-adjacent grid cells `u, v` belong to a common `2 × 2`
grid square `q ∈ Fin M × Fin N`. -/
lemma exists_isIncidentGridSquare_of_isGridAdj4 {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {u v : Fin (M + 1) × Fin (N + 1)} (hadj : IsGridAdj4 u v) :
    ∃ q : Fin M × Fin N, IsIncidentGridSquare u q ∧ IsIncidentGridSquare v q := by
  have hexIdx : ∀ {K : ℕ} (hK : 0 < K) (w : Fin (K + 1)),
      ∃ a : Fin K, w = a.castSucc ∨ w = a.succ := fun {K} hK w ↦ by
    by_cases hw : w.val < K
    · exact ⟨⟨w.val, hw⟩, Or.inl (Fin.ext rfl)⟩
    · exact ⟨⟨K - 1, by omega⟩, Or.inr (Fin.ext (by have := w.isLt; dsimp; omega))⟩
  rcases hadj with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · obtain ⟨b, hb⟩ := hexIdx hN u.2
    exact ⟨(⟨u.1.val, by have := v.1.isLt; omega⟩, b), ⟨Or.inl (Fin.ext rfl), hb⟩,
      ⟨Or.inr (Fin.ext hx.symm), hy ▸ hb⟩⟩
  · obtain ⟨b, hb⟩ := hexIdx hN v.2
    exact ⟨(⟨v.1.val, by have := u.1.isLt; omega⟩, b), ⟨Or.inr (Fin.ext hx.symm), hy.symm ▸ hb⟩,
      ⟨Or.inl (Fin.ext rfl), hb⟩⟩
  · obtain ⟨a, ha⟩ := hexIdx hM u.1
    exact ⟨(a, ⟨u.2.val, by have := v.2.isLt; omega⟩), ⟨ha, Or.inl (Fin.ext rfl)⟩,
      ⟨hx ▸ ha, Or.inr (Fin.ext hy.symm)⟩⟩
  · obtain ⟨a, ha⟩ := hexIdx hM v.1
    exact ⟨(a, ⟨v.2.val, by have := u.2.isLt; omega⟩), ⟨hx.symm ▸ ha, Or.inr (Fin.ext hy.symm)⟩,
      ⟨ha, Or.inl (Fin.ext rfl)⟩⟩

end GridCellsAndAdjacency

section GridCochainComplex

/-- Discrete gradient coboundary `R`-linear map `d₀` on an active grid subset `A` over a ring
`R`. -/
def gridGrad (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    (A → R) →ₗ[R] (gridHorizAdj A ⊕ gridVertAdj A → R) where
  toFun f s := match s with
    | Sum.inl e =>
      f ⟨(e.val.1.succ, e.val.2), (mem_gridHorizAdj.mp e.property).2⟩ -
        f ⟨(e.val.1.castSucc, e.val.2), (mem_gridHorizAdj.mp e.property).1⟩
    | Sum.inr e =>
      f ⟨(e.val.1, e.val.2.succ), (mem_gridVertAdj.mp e.property).2⟩ -
        f ⟨(e.val.1, e.val.2.castSucc), (mem_gridVertAdj.mp e.property).1⟩
  map_add' f g := by ext (e | e) <;> simp only [Pi.add_apply] <;> abel
  map_smul' r f := by
    ext (e | e) <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub]

/-- Definitional expansion of `Combinatorics.Grid.gridGrad`. -/
lemma gridGrad_def (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (f : A → R) (s : gridHorizAdj A ⊕ gridVertAdj A) :
    gridGrad R A f s = match s with
      | Sum.inl e =>
        f ⟨(e.val.1.succ, e.val.2), (mem_gridHorizAdj.mp e.property).2⟩ -
          f ⟨(e.val.1.castSucc, e.val.2), (mem_gridHorizAdj.mp e.property).1⟩
      | Sum.inr e =>
        f ⟨(e.val.1, e.val.2.succ), (mem_gridVertAdj.mp e.property).2⟩ -
          f ⟨(e.val.1, e.val.2.castSucc), (mem_gridVertAdj.mp e.property).1⟩ := rfl

/-- Evaluation of `Combinatorics.Grid.gridGrad` on a horizontal active edge. -/
@[simp, grind =] lemma gridGrad_apply_inl {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (f : A → R) (e : gridHorizAdj A) :
    gridGrad R A f (Sum.inl e) =
      f ⟨(e.val.1.succ, e.val.2), (mem_gridHorizAdj.mp e.property).2⟩ -
        f ⟨(e.val.1.castSucc, e.val.2), (mem_gridHorizAdj.mp e.property).1⟩ := rfl

/-- Evaluation of `Combinatorics.Grid.gridGrad` on a vertical active edge. -/
@[simp, grind =] lemma gridGrad_apply_inr {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (f : A → R) (e : gridVertAdj A) :
    gridGrad R A f (Sum.inr e) =
      f ⟨(e.val.1, e.val.2.succ), (mem_gridVertAdj.mp e.property).2⟩ -
        f ⟨(e.val.1, e.val.2.castSucc), (mem_gridVertAdj.mp e.property).1⟩ := rfl

/-- Discrete curl coboundary `R`-linear map `d₁` on an active grid subset `A` over a ring `R`. -/
def gridCurl (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    (gridHorizAdj A ⊕ gridVertAdj A → R) →ₗ[R] (gridSquares A → R) where
  toFun ω q :=
    have hq := mem_gridSquares.mp q.property
    ω (Sum.inl ⟨(q.val.1, q.val.2.castSucc), mem_gridHorizAdj.mpr ⟨hq.1, hq.2.1⟩⟩) +
      ω (Sum.inr ⟨(q.val.1.succ, q.val.2), mem_gridVertAdj.mpr ⟨hq.2.1, hq.2.2.2⟩⟩) -
      ω (Sum.inl ⟨(q.val.1, q.val.2.succ), mem_gridHorizAdj.mpr ⟨hq.2.2.1, hq.2.2.2⟩⟩) -
      ω (Sum.inr ⟨(q.val.1.castSucc, q.val.2), mem_gridVertAdj.mpr ⟨hq.1, hq.2.2.1⟩⟩)
  map_add' ω₁ ω₂ := by ext q; simp only [Pi.add_apply]; abel
  map_smul' r ω := by
    ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sub]

/-- Definitional expansion of `Combinatorics.Grid.gridCurl`. -/
lemma gridCurl_def (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (ω : gridHorizAdj A ⊕ gridVertAdj A → R) :
    gridCurl R A ω = fun q ↦
      ω (Sum.inl ⟨(q.val.1, q.val.2.castSucc),
          mem_gridHorizAdj.mpr ⟨(mem_gridSquares.mp q.property).1,
            (mem_gridSquares.mp q.property).2.1⟩⟩) +
        ω (Sum.inr ⟨(q.val.1.succ, q.val.2),
          mem_gridVertAdj.mpr ⟨(mem_gridSquares.mp q.property).2.1,
            (mem_gridSquares.mp q.property).2.2.2⟩⟩) -
        ω (Sum.inl ⟨(q.val.1, q.val.2.succ),
          mem_gridHorizAdj.mpr ⟨(mem_gridSquares.mp q.property).2.2.1,
            (mem_gridSquares.mp q.property).2.2.2⟩⟩) -
        ω (Sum.inr ⟨(q.val.1.castSucc, q.val.2),
          mem_gridVertAdj.mpr ⟨(mem_gridSquares.mp q.property).1,
            (mem_gridSquares.mp q.property).2.2.1⟩⟩) := rfl

/-- Evaluation of `Combinatorics.Grid.gridCurl` on an active `2 × 2` square. -/
@[simp, grind =] lemma gridCurl_apply {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (ω : gridHorizAdj A ⊕ gridVertAdj A → R)
    (q : gridSquares A) :
    gridCurl R A ω q =
      ω (Sum.inl ⟨(q.val.1, q.val.2.castSucc),
          mem_gridHorizAdj.mpr ⟨(mem_gridSquares.mp q.property).1,
            (mem_gridSquares.mp q.property).2.1⟩⟩) +
        ω (Sum.inr ⟨(q.val.1.succ, q.val.2),
          mem_gridVertAdj.mpr ⟨(mem_gridSquares.mp q.property).2.1,
            (mem_gridSquares.mp q.property).2.2.2⟩⟩) -
        ω (Sum.inl ⟨(q.val.1, q.val.2.succ),
          mem_gridHorizAdj.mpr ⟨(mem_gridSquares.mp q.property).2.2.1,
            (mem_gridSquares.mp q.property).2.2.2⟩⟩) -
        ω (Sum.inr ⟨(q.val.1.castSucc, q.val.2),
          mem_gridVertAdj.mpr ⟨(mem_gridSquares.mp q.property).1,
            (mem_gridSquares.mp q.property).2.2.1⟩⟩) :=
  rfl

/-- Discrete `1`-boundary `R`-linear map `∂₁` over a ring `R`, formally adjoint to
`Combinatorics.Grid.gridGrad`. -/
def gridBound1 (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    (gridHorizAdj A ⊕ gridVertAdj A → R) →ₗ[R] (A → R) where
  toFun c p :=
    (∑ e : gridHorizAdj A,
      ((if (e.val.1.succ, e.val.2) = p.val then c (Sum.inl e) else 0) -
       (if (e.val.1.castSucc, e.val.2) = p.val then c (Sum.inl e) else 0))) +
    (∑ e : gridVertAdj A,
      ((if (e.val.1, e.val.2.succ) = p.val then c (Sum.inr e) else 0) -
       (if (e.val.1, e.val.2.castSucc) = p.val then c (Sum.inr e) else 0)))
  map_add' c₁ c₂ := by
    ext p; simp only [Pi.add_apply]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> abel
  map_smul' r c := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by
      split_ifs <;> simp only [mul_sub, mul_zero, sub_zero]

/-- Definitional expansion of `Combinatorics.Grid.gridBound1`. -/
lemma gridBound1_def (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (c : gridHorizAdj A ⊕ gridVertAdj A → R) :
    gridBound1 R A c = fun p ↦
      (∑ e : gridHorizAdj A,
        ((if (e.val.1.succ, e.val.2) = p.val then c (Sum.inl e) else 0) -
         (if (e.val.1.castSucc, e.val.2) = p.val then c (Sum.inl e) else 0))) +
      (∑ e : gridVertAdj A,
        ((if (e.val.1, e.val.2.succ) = p.val then c (Sum.inr e) else 0) -
         (if (e.val.1, e.val.2.castSucc) = p.val then c (Sum.inr e) else 0))) := rfl

/-- Evaluation of `Combinatorics.Grid.gridBound1` at an active cell `p ∈ A`. -/
@[simp, grind =] lemma gridBound1_apply {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (c : gridHorizAdj A ⊕ gridVertAdj A → R) (p : A) :
    gridBound1 R A c p =
      (∑ e : gridHorizAdj A,
        ((if (e.val.1.succ, e.val.2) = p.val then c (Sum.inl e) else 0) -
         (if (e.val.1.castSucc, e.val.2) = p.val then c (Sum.inl e) else 0))) +
      (∑ e : gridVertAdj A,
        ((if (e.val.1, e.val.2.succ) = p.val then c (Sum.inr e) else 0) -
         (if (e.val.1, e.val.2.castSucc) = p.val then c (Sum.inr e) else 0))) := rfl

/-- Discrete `2`-boundary `R`-linear map `∂₂` over a ring `R`, formally adjoint to
`Combinatorics.Grid.gridCurl`. -/
def gridBound2 (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    (gridSquares A → R) →ₗ[R] (gridHorizAdj A ⊕ gridVertAdj A → R) where
  toFun σ s := match s with
    | Sum.inl e =>
      ∑ q : gridSquares A,
        ((if (q.val.1, q.val.2.castSucc) = e.val then σ q else 0) -
         (if (q.val.1, q.val.2.succ) = e.val then σ q else 0))
    | Sum.inr e =>
      ∑ q : gridSquares A,
        ((if (q.val.1.succ, q.val.2) = e.val then σ q else 0) -
         (if (q.val.1.castSucc, q.val.2) = e.val then σ q else 0))
  map_add' σ₁ σ₂ := by
    ext (e | e) <;> simp only [Pi.add_apply, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> abel
  map_smul' r σ := by
    ext (e | e) <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] <;>
      refine Finset.sum_congr rfl fun q _ ↦ by
        split_ifs <;> simp only [mul_sub, mul_zero, sub_zero]

/-- Definitional expansion of `Combinatorics.Grid.gridBound2`. -/
lemma gridBound2_def (R : Type*) [Ring R] {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (σ : gridSquares A → R) (s : gridHorizAdj A ⊕ gridVertAdj A) :
    gridBound2 R A σ s = match s with
      | Sum.inl e =>
        ∑ q : gridSquares A,
          ((if (q.val.1, q.val.2.castSucc) = e.val then σ q else 0) -
           (if (q.val.1, q.val.2.succ) = e.val then σ q else 0))
      | Sum.inr e =>
        ∑ q : gridSquares A,
          ((if (q.val.1.succ, q.val.2) = e.val then σ q else 0) -
           (if (q.val.1.castSucc, q.val.2) = e.val then σ q else 0)) := rfl

/-- Evaluation of `Combinatorics.Grid.gridBound2` on a horizontal active edge. -/
@[simp, grind =] lemma gridBound2_apply_inl {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (σ : gridSquares A → R) (e : gridHorizAdj A) :
    gridBound2 R A σ (Sum.inl e) =
      ∑ q : gridSquares A,
        ((if (q.val.1, q.val.2.castSucc) = e.val then σ q else 0) -
         (if (q.val.1, q.val.2.succ) = e.val then σ q else 0)) := rfl

/-- Evaluation of `Combinatorics.Grid.gridBound2` on a vertical active edge. -/
@[simp, grind =] lemma gridBound2_apply_inr {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (σ : gridSquares A → R) (e : gridVertAdj A) :
    gridBound2 R A σ (Sum.inr e) =
      ∑ q : gridSquares A,
        ((if (q.val.1.succ, q.val.2) = e.val then σ q else 0) -
         (if (q.val.1.castSucc, q.val.2) = e.val then σ q else 0)) := rfl

/-- Cochain complex property `d₁ (d₀ f) = 0` over any ring `R`. -/
@[simp] lemma gridCurl_comp_gridGrad {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (f : A → R) :
    gridCurl R A (gridGrad R A f) = 0 := by
  ext q; simp only [gridCurl_apply, gridGrad_apply_inl, gridGrad_apply_inr, Pi.zero_apply]; abel

/-- Linear-map composition `d₁ ∘ₗ d₀ = 0` over any ring `R`. -/
@[simp] lemma gridCurl_comp_gridGrad_eq_zero (R : Type*) [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    (gridCurl R A).comp (gridGrad R A) = 0 := LinearMap.ext (gridCurl_comp_gridGrad A)

/-- The range of `Combinatorics.Grid.gridGrad` lies in the kernel of
`Combinatorics.Grid.gridCurl`. -/
lemma range_gridGrad_le_ker_gridCurl (R : Type*) [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    LinearMap.range (gridGrad R A) ≤ LinearMap.ker (gridCurl R A) := by
  rintro _ ⟨f, rfl⟩; exact LinearMap.mem_ker.mpr (gridCurl_comp_gridGrad A f)

/-- Surjectivity of discrete curl `d₁` over any ring `R`. -/
theorem surjective_gridCurl (R : Type*) [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    Function.Surjective (gridCurl R A) := by
  intro η
  let ηExt : Fin M × Fin N → R := fun q ↦ if h : q ∈ gridSquares A then η ⟨q, h⟩ else 0
  let ω : gridHorizAdj A ⊕ gridVertAdj A → R := fun s ↦ match s with
    | Sum.inl _ => 0
    | Sum.inr e => ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < e.val.1.val), ηExt (k, e.val.2)
  refine ⟨ω, funext fun q ↦ ?_⟩
  simp only [gridCurl_apply, ω]
  have hfilt : Finset.univ.filter (fun k : Fin M ↦ k.val < q.val.1.succ.val) =
      insert q.val.1 (Finset.univ.filter (fun k : Fin M ↦ k.val < q.val.1.castSucc.val)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  have hnotmem : q.val.1 ∉ Finset.univ.filter (fun k : Fin M ↦ k.val < q.val.1.castSucc.val) := by
    simp
  have hq_eta : ηExt q.val = η q := by simp only [ηExt, q.property, ↓reduceDIte]
  rw [hfilt, Finset.sum_insert hnotmem, Prod.mk.eta, hq_eta]; abel

/-- Any `0`-cochain `f ∈ ker d₀` over a ring `R` takes equal values on four-adjacent active cells
`u, v ∈ A`. -/
lemma apply_eq_of_ker_gridGrad_of_isGridAdj4 {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {f : A → R} (hf : gridGrad R A f = 0)
    {u v : Fin (M + 1) × Fin (N + 1)} (hu : u ∈ A) (hv : v ∈ A) (hadj : IsGridAdj4 u v) :
    f ⟨u, hu⟩ = f ⟨v, hv⟩ := by
  have hH : ∀ {x y : Fin (M + 1) × Fin (N + 1)} (hx : x ∈ A) (hy : y ∈ A),
      x.2 = y.2 → x.1.val + 1 = y.1.val → f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
    intro x y hxA hyA h2 h1
    let i : Fin M := ⟨x.1.val, by have := y.1.isLt; omega⟩
    have hx_eq : (i.castSucc, x.2) = x := Prod.ext (Fin.ext rfl) rfl
    have hy_eq : (i.succ, x.2) = y := Prod.ext (Fin.ext h1) h2
    have he : (i, x.2) ∈ gridHorizAdj A := mem_gridHorizAdj.mpr ⟨hx_eq ▸ hxA, hy_eq ▸ hyA⟩
    have h0 := congrFun hf (Sum.inl ⟨(i, x.2), he⟩)
    have hp₁ : (⟨(i.succ, x.2), (mem_gridHorizAdj.mp he).2⟩ : A) = ⟨y, hyA⟩ := Subtype.ext hy_eq
    have hp₂ : (⟨(i.castSucc, x.2), (mem_gridHorizAdj.mp he).1⟩ : A) = ⟨x, hxA⟩ := Subtype.ext hx_eq
    rw [gridGrad_apply_inl, Pi.zero_apply, hp₁, hp₂] at h0
    exact (sub_eq_zero.mp h0).symm
  have hV : ∀ {x y : Fin (M + 1) × Fin (N + 1)} (hx : x ∈ A) (hy : y ∈ A),
      x.1 = y.1 → x.2.val + 1 = y.2.val → f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
    intro x y hxA hyA h1 h2
    let j : Fin N := ⟨x.2.val, by have := y.2.isLt; omega⟩
    have hx_eq : (x.1, j.castSucc) = x := Prod.ext rfl (Fin.ext rfl)
    have hy_eq : (x.1, j.succ) = y := Prod.ext h1 (Fin.ext h2)
    have he : (x.1, j) ∈ gridVertAdj A := mem_gridVertAdj.mpr ⟨hx_eq ▸ hxA, hy_eq ▸ hyA⟩
    have h0 := congrFun hf (Sum.inr ⟨(x.1, j), he⟩)
    have hp₁ : (⟨(x.1, j.succ), (mem_gridVertAdj.mp he).2⟩ : A) = ⟨y, hyA⟩ := Subtype.ext hy_eq
    have hp₂ : (⟨(x.1, j.castSucc), (mem_gridVertAdj.mp he).1⟩ : A) = ⟨x, hxA⟩ := Subtype.ext hx_eq
    rw [gridGrad_apply_inr, Pi.zero_apply, hp₁, hp₂] at h0
    exact (sub_eq_zero.mp h0).symm
  rcases hadj with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact hH hu hv hy hx
  · exact (hH hv hu hy.symm hx).symm
  · exact hV hu hv hx hy
  · exact (hV hv hu hx.symm hy).symm

/-- Any `0`-cochain `f ∈ ker d₀` over a ring `R` is constant along four-connected paths in `A`. -/
lemma apply_eq_of_ker_gridGrad_of_reflTransGen {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {f : A → R} (hf : gridGrad R A f = 0)
    {p₀ q : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A) (hq : q ∈ A)
    (hpath : Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ q) :
    f ⟨q, hq⟩ = f ⟨p₀, hp₀⟩ := by
  induction hpath with
  | refl => rfl
  | tail _ hxy ih =>
    exact (apply_eq_of_ker_gridGrad_of_isGridAdj4 hf hxy.1 hq hxy.2.2).symm.trans (ih hxy.1)

/-- Canonical `R`-linear isomorphism `ker d₀ ≃ₗ[R] R` over a ring `R` given by evaluation at
`p₀ ∈ A` whenever `A` is four-connected from `p₀`. -/
def kerGridGradEquiv (R : Type*) [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p) :
    LinearMap.ker (gridGrad R A) ≃ₗ[R] R where
  toFun f := f.val ⟨p₀, hp₀⟩
  invFun r := ⟨fun _ ↦ r, by ext (e | e) <;> simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun ⟨q, hq⟩ ↦
    (apply_eq_of_ker_gridGrad_of_reflTransGen f.property hp₀ hq (hConn q hq)).symm)
  right_inv _ := rfl

/-- Definitional expansion of `Combinatorics.Grid.kerGridGradEquiv`. -/
lemma kerGridGradEquiv_def (R : Type*) [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p) :
    (kerGridGradEquiv R hp₀ hConn : LinearMap.ker (gridGrad R A) → R) =
      fun f ↦ f.val ⟨p₀, hp₀⟩ := rfl

/-- Forward evaluation of `Combinatorics.Grid.kerGridGradEquiv` at `p₀ ∈ A`. -/
@[simp, grind =] lemma kerGridGradEquiv_apply {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p)
    (f : LinearMap.ker (gridGrad R A)) :
    kerGridGradEquiv R hp₀ hConn f = f.val ⟨p₀, hp₀⟩ := rfl

/-- Inverse evaluation of `Combinatorics.Grid.kerGridGradEquiv` as the constant `0`-cochain. -/
@[simp, grind =] lemma coe_kerGridGradEquiv_symm_apply {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p)
    (r : R) (q : A) :
    ((kerGridGradEquiv R hp₀ hConn).symm r : A → R) q = r := rfl

/-- On any nonempty four-connected active grid set `A` over a ring `R` satisfying
`StrongRankCondition R`, `finrank R (ker d₀) = 1`. -/
theorem finrank_ker_gridGrad (R : Type*) [Ring R] [StrongRankCondition R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p) :
    Module.finrank R (LinearMap.ker (gridGrad R A)) = 1 := by
  rw [(kerGridGradEquiv R hp₀ hConn).finrank_eq, Module.finrank_self]

/-- Formal Stokes adjointness in degree `1` over any ring `R`:
`∑ p ∈ A, (∂₁ c)(p) * f(p) = ∑ s ∈ E(A), c(s) * (d₀ f)(s)`. -/
lemma gridBound1_adjoint {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (c : gridHorizAdj A ⊕ gridVertAdj A → R) (f : A → R) :
    ∑ p : A, gridBound1 R A c p * f p =
      ∑ s : gridHorizAdj A ⊕ gridVertAdj A, c s * gridGrad R A f s := by
  rw [Fintype.sum_sum_type]
  simp only [gridBound1_apply, gridGrad_apply_inl, gridGrad_apply_inr, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    rw [sum_subtype_ite_eq (e.val.1.succ, e.val.2) (mem_gridHorizAdj.mp e.property).2
      (fun x ↦ c (Sum.inl e) * f x)]
    rw [sum_subtype_ite_eq (e.val.1.castSucc, e.val.2) (mem_gridHorizAdj.mp e.property).1
      (fun x ↦ c (Sum.inl e) * f x), mul_sub]
  · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    rw [sum_subtype_ite_eq (e.val.1, e.val.2.succ) (mem_gridVertAdj.mp e.property).2
      (fun x ↦ c (Sum.inr e) * f x)]
    rw [sum_subtype_ite_eq (e.val.1, e.val.2.castSucc) (mem_gridVertAdj.mp e.property).1
      (fun x ↦ c (Sum.inr e) * f x), mul_sub]

/-- Formal Stokes adjointness in degree `2` over any ring `R`:
`∑ q ∈ Q(A), (d₁ ω)(q) * σ(q) = ∑ s ∈ E(A), ω(s) * (∂₂ σ)(s)`. -/
lemma gridBound2_adjoint {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (ω : gridHorizAdj A ⊕ gridVertAdj A → R) (σ : gridSquares A → R) :
    ∑ q : gridSquares A, gridCurl R A ω q * σ q =
      ∑ s : gridHorizAdj A ⊕ gridVertAdj A, ω s * gridBound2 R A σ s := by
  rw [Fintype.sum_sum_type]
  have hrhsH : ∑ e : gridHorizAdj A, ω (Sum.inl e) * gridBound2 R A σ (Sum.inl e) =
      ∑ q : gridSquares A,
        (ω (Sum.inl ⟨(q.val.1, q.val.2.castSucc),
          mem_gridHorizAdj.mpr ⟨(mem_gridSquares.mp q.property).1,
            (mem_gridSquares.mp q.property).2.1⟩⟩) -
         ω (Sum.inl ⟨(q.val.1, q.val.2.succ),
          mem_gridHorizAdj.mpr ⟨(mem_gridSquares.mp q.property).2.2.1,
            (mem_gridSquares.mp q.property).2.2.2⟩⟩)) * σ q := by
    simp only [gridBound2_apply_inl, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    have hq := mem_gridSquares.mp q.property
    rw [sum_subtype_ite_eq (q.val.1, q.val.2.castSucc) (mem_gridHorizAdj.mpr ⟨hq.1, hq.2.1⟩)
      (fun e ↦ ω (Sum.inl e) * σ q)]
    rw [sum_subtype_ite_eq (q.val.1, q.val.2.succ) (mem_gridHorizAdj.mpr ⟨hq.2.2.1, hq.2.2.2⟩)
      (fun e ↦ ω (Sum.inl e) * σ q), sub_mul]
  have hrhsV : ∑ e : gridVertAdj A, ω (Sum.inr e) * gridBound2 R A σ (Sum.inr e) =
      ∑ q : gridSquares A,
        (ω (Sum.inr ⟨(q.val.1.succ, q.val.2),
          mem_gridVertAdj.mpr ⟨(mem_gridSquares.mp q.property).2.1,
            (mem_gridSquares.mp q.property).2.2.2⟩⟩) -
         ω (Sum.inr ⟨(q.val.1.castSucc, q.val.2),
          mem_gridVertAdj.mpr ⟨(mem_gridSquares.mp q.property).1,
            (mem_gridSquares.mp q.property).2.2.1⟩⟩)) * σ q := by
    simp only [gridBound2_apply_inr, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    have hq := mem_gridSquares.mp q.property
    rw [sum_subtype_ite_eq (q.val.1.succ, q.val.2) (mem_gridVertAdj.mpr ⟨hq.2.1, hq.2.2.2⟩)
      (fun e ↦ ω (Sum.inr e) * σ q)]
    rw [sum_subtype_ite_eq (q.val.1.castSucc, q.val.2) (mem_gridVertAdj.mpr ⟨hq.1, hq.2.2.1⟩)
      (fun e ↦ ω (Sum.inr e) * σ q), sub_mul]
  rw [hrhsH, hrhsV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [gridCurl_apply]; simp only [add_mul, sub_mul]; abel

/-- Chain complex property `∂₁ (∂₂ σ) = 0` over any ring `R`. -/
@[simp] lemma gridBound1_comp_gridBound2 {R : Type*} [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) (σ : gridSquares A → R) :
    gridBound1 R A (gridBound2 R A σ) = 0 := by
  classical
  ext p
  let δ : A → R := fun x ↦ if x = p then 1 else 0
  have hcomm : ∀ s : gridHorizAdj A ⊕ gridVertAdj A,
      gridBound2 R A σ s * gridGrad R A δ s = gridGrad R A δ s * gridBound2 R A σ s := by
    rintro (e | e) <;> simp only [gridGrad_apply_inl, gridGrad_apply_inr, δ] <;>
      split_ifs <;> simp
  calc gridBound1 R A (gridBound2 R A σ) p
      = ∑ x : A, gridBound1 R A (gridBound2 R A σ) x * δ x := by
        rw [Finset.sum_eq_single p]
        · simp [δ]
        · intro x _ hne; simp [δ, hne]
        · simp
    _ = ∑ s, gridBound2 R A σ s * gridGrad R A δ s := gridBound1_adjoint A (gridBound2 R A σ) δ
    _ = ∑ s, gridGrad R A δ s * gridBound2 R A σ s := Finset.sum_congr rfl fun s _ ↦ hcomm s
    _ = ∑ q, gridCurl R A (gridGrad R A δ) q * σ q := (gridBound2_adjoint A (gridGrad R A δ) σ).symm
    _ = 0 := by rw [gridCurl_comp_gridGrad]; simp

/-- Linear-map composition `∂₁ ∘ₗ ∂₂ = 0` over any ring `R`. -/
@[simp] lemma gridBound1_comp_gridBound2_eq_zero (R : Type*) [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    (gridBound1 R A).comp (gridBound2 R A) = 0 := LinearMap.ext (gridBound1_comp_gridBound2 A)

/-- The range of `Combinatorics.Grid.gridBound2` lies in the kernel of
`Combinatorics.Grid.gridBound1`. -/
lemma range_gridBound2_le_ker_gridBound1 (R : Type*) [Ring R] {M N : ℕ}
    (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    LinearMap.range (gridBound2 R A) ≤ LinearMap.ker (gridBound1 R A) := by
  rintro _ ⟨σ, rfl⟩; exact LinearMap.mem_ker.mpr (gridBound1_comp_gridBound2 A σ)

end GridCochainComplex

end Combinatorics.Grid
