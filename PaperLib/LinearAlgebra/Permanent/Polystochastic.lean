module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Combinatorics.Hall.Finite

/-!
# Multidimensional Permanents, `k`-Stochastic Hypermatrices, and the Polystochastic Conjecture

Foundational theory for permanents of order-`d` cubical hypermatrices, `k`-planes,
`k`-stochastic and polystochastic hypermatrices, and the Polystochastic Permanent Conjecture
following A. A. Taranenko (*Permanents of multidimensional matrices: properties and applications*,
Diskretn. Anal. Issled. Oper. **23** (2016), no. 4, 35–101; transl. J. Appl. Ind. Math. **10**
(2016), 567–604), H. J. Ryser (1967), and I. M. Wanless (2011).

## Main declarations

* `Hypermatrix.IsDiagonal`, `Hypermatrix.diagonals`, `Hypermatrix.permanent`: diagonals of an
  order-`d`, size-`n` hypermatrix and the multidimensional permanent over a commutative semiring.
* `Hypermatrix.permanent_nonneg`, `Hypermatrix.permanent_smul`,
  `Hypermatrix.permanent_eq_of_perm_coords`, `Hypermatrix.permanent_eq_of_perm_hyperplanes`,
  `Hypermatrix.permanent_succ_eq_sum_perm`, `Hypermatrix.permanent_two_eq_matrix_permanent`,
  `Hypermatrix.permanent_one_eq_prod`, `Hypermatrix.permanent_order_one`: nonnegativity, scaling,
  coordinate and hyperplane permutation invariances, and reductions to permutations, matrices,
  one-dimensional products, and order-`1` hypermatrices.
* `Hypermatrix.planeFinset`, `Hypermatrix.card_planeFinset`: `k`-planes formed by fixing `d - k`
  coordinates of a multi-index.
* `Hypermatrix.IsKStochastic`, `Hypermatrix.IsPolystochastic`,
  `Hypermatrix.isPolystochastic_two_iff_mem_doublyStochastic`,
  `Hypermatrix.IsKStochastic.sum_planeFinset`, `Hypermatrix.IsKStochastic.smul_inv_card`,
  `Hypermatrix.isKStochastic_zero_allOnesTensor`, `Hypermatrix.isPolystochastic_uniform`:
  `k`-stochastic and polystochastic hypermatrices, identification with doubly stochastic matrices
  for `d = 2`, plane-sum scaling, and uniform witnesses.
* `Hypermatrix.PolystochasticPermanentConjecture`,
  `Hypermatrix.permanent_pos_of_isPolystochastic_one_iff`,
  `Hypermatrix.permanent_pos_of_isPolystochastic_one_of_pos`,
  `Hypermatrix.exists_isPolystochastic_one_permanent_eq_zero`,
  `Hypermatrix.permanent_pos_of_isPolystochastic_two`,
  `Hypermatrix.permanent_pos_of_isPolystochastic_order_one`,
  `Hypermatrix.exists_isPolystochastic_permanent_eq_zero_fin_three_two`: the Polystochastic
  Permanent Conjecture (`2 ≤ d`), complete `d = 1` characterization and counterexamples,
  positivity for `d = 2` via Hall's Marriage Theorem, positivity for `n = 1`, and the `d = 3`,
  `n = 2` parity zero-permanent sharpness witness.

## References

* Anna A. Taranenko, *Products of multidimensional matrices, stochastic matrices, and
  permanents*, arXiv:2303.17278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hypermatrix

/-! ### Section 1: Diagonals and multidimensional permanents -/

section Diagonals

/-- A subset `D` of multi-indices `Fin d → Fin n` is a *diagonal* if it has cardinality `n` and
every pair of distinct multi-indices in `D` differs in every coordinate. -/
def IsDiagonal {d n : ℕ} (D : Finset (Fin d → Fin n)) : Prop :=
  D.card = n ∧ ∀ α ∈ D, ∀ β ∈ D, α ≠ β → ∀ k : Fin d, α k ≠ β k

theorem isDiagonal_def {d n : ℕ} (D : Finset (Fin d → Fin n)) :
    IsDiagonal D = (D.card = n ∧ ∀ α ∈ D, ∀ β ∈ D, α ≠ β → ∀ k : Fin d, α k ≠ β k) := rfl

@[simp, grind =]
theorem isDiagonal_iff {d n : ℕ} (D : Finset (Fin d → Fin n)) :
    IsDiagonal D ↔ D.card = n ∧ ∀ α ∈ D, ∀ β ∈ D, α ≠ β → ∀ k : Fin d, α k ≠ β k := Iff.rfl

/-- Computable decidability of `IsDiagonal`. -/
instance instDecidablePredIsDiagonal (d n : ℕ) :
    DecidablePred (IsDiagonal (d := d) (n := n)) := fun D ↦
  decidable_of_iff (D.card = n ∧ ∀ α ∈ D, ∀ β ∈ D, α ≠ β → ∀ k : Fin d, α k ≠ β k)
    (isDiagonal_iff D).symm

/-- The finset of all diagonals of an order-`d` hypermatrix of order `n`. -/
def diagonals (d n : ℕ) : Finset (Finset (Fin d → Fin n)) :=
  Finset.univ.filter IsDiagonal

theorem diagonals_def (d n : ℕ) :
    diagonals d n = Finset.univ.filter IsDiagonal := rfl

@[simp, grind =]
theorem mem_diagonals_iff {d n : ℕ} {D : Finset (Fin d → Fin n)} :
    D ∈ diagonals d n ↔ IsDiagonal D := by
  simp [diagonals_def]

end Diagonals

section PermanentBasic

/-- The multidimensional permanent of an order-`d` cubical hypermatrix `A` of order `n` over a
commutative semiring `R`, defined as `∑ D ∈ diagonals d n, ∏ α ∈ D, A α`. -/
def permanent {d n : ℕ} {R : Type*} [CommSemiring R] (A : Hypermatrix d (Fin n) R) : R :=
  ∑ D ∈ diagonals d n, ∏ α ∈ D, A α

theorem permanent_def {d n : ℕ} {R : Type*} [CommSemiring R] (A : Hypermatrix d (Fin n) R) :
    A.permanent = ∑ D ∈ diagonals d n, ∏ α ∈ D, A α := rfl

/-- The permanent of an entrywise nonnegative hypermatrix is nonnegative. -/
theorem permanent_nonneg {d n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Hypermatrix d (Fin n) R} (hA : A.IsNonneg) : 0 ≤ A.permanent := by
  rw [permanent_def]
  exact Finset.sum_nonneg fun D _ ↦ Finset.prod_nonneg fun α _ ↦ (isNonneg_iff A).mp hA α

/-- Scaling an order-`d` hypermatrix of order `n` by `c` scales its permanent by `c ^ n`. -/
@[simp]
theorem permanent_smul {d n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Hypermatrix d (Fin n) R) :
    (c • A).permanent = c ^ n * A.permanent := by
  rw [permanent_def, permanent_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hcard : D.card = n := ((isDiagonal_iff D).mp (mem_diagonals_iff.mp hD)).1
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hcard]

private theorem permanent_comp_equiv {d n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin n) R) (e : (Fin d → Fin n) ≃ (Fin d → Fin n))
    (he : ∀ D : Finset (Fin d → Fin n), IsDiagonal D → IsDiagonal (D.map e.toEmbedding))
    (hesymm : ∀ D : Finset (Fin d → Fin n),
      IsDiagonal D → IsDiagonal (D.map e.symm.toEmbedding)) :
    permanent (fun α ↦ A (e α)) = A.permanent := by
  rw [permanent_def, permanent_def]
  refine Finset.sum_bij (fun D _ ↦ D.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro D hD
    exact mem_diagonals_iff.mpr (he D (mem_diagonals_iff.mp hD))
  · intro D₁ _ D₂ _ hD
    ext α
    have hmem : e α ∈ D₁.map e.toEmbedding ↔ e α ∈ D₂.map e.toEmbedding := by rw [hD]
    simpa using hmem
  · intro D' hD'
    refine ⟨D'.map e.symm.toEmbedding,
      mem_diagonals_iff.mpr (hesymm D' (mem_diagonals_iff.mp hD')), ?_⟩
    ext α
    simp
  · intro D _
    rw [Finset.prod_map]
    rfl

private def coordPermEquiv {d n : ℕ} (σ : Equiv.Perm (Fin d)) :
    (Fin d → Fin n) ≃ (Fin d → Fin n) where
  toFun α := α ∘ σ
  invFun α := α ∘ σ.symm
  left_inv α := funext fun k ↦ by simp
  right_inv α := funext fun k ↦ by simp

private lemma isDiagonal_map_coordPermEquiv {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (D : Finset (Fin d → Fin n)) (hD : IsDiagonal D) :
    IsDiagonal (D.map (coordPermEquiv σ).toEmbedding) := by
  rcases (isDiagonal_iff D).mp hD with ⟨hcard, hdiff⟩
  refine (isDiagonal_iff _).mpr ⟨by simp [hcard], fun α' hα' β' hβ' hne k ↦ ?_⟩
  rcases Finset.mem_map.mp hα' with ⟨α, hα, rfl⟩
  rcases Finset.mem_map.mp hβ' with ⟨β, hβ, rfl⟩
  have hαβ : α ≠ β := fun heq ↦ hne (by subst heq; rfl)
  exact hdiff α hα β hβ hαβ (σ k)

/-- Permuting the coordinate modes does not change the permanent of a hypermatrix. -/
theorem permanent_eq_of_perm_coords {d n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin n) R) (σ : Equiv.Perm (Fin d)) :
    permanent (fun α ↦ A (α ∘ σ)) = A.permanent := by
  have hsymm : (coordPermEquiv (n := n) σ).symm = coordPermEquiv σ.symm := rfl
  refine permanent_comp_equiv A (coordPermEquiv σ) (isDiagonal_map_coordPermEquiv σ) ?_
  rw [hsymm]
  exact isDiagonal_map_coordPermEquiv σ.symm

private lemma isDiagonal_map_piCongrRight {d n : ℕ} (τ : Fin d → Equiv.Perm (Fin n))
    (D : Finset (Fin d → Fin n)) (hD : IsDiagonal D) :
    IsDiagonal (D.map (Equiv.piCongrRight τ).toEmbedding) := by
  rcases (isDiagonal_iff D).mp hD with ⟨hcard, hdiff⟩
  refine (isDiagonal_iff _).mpr ⟨by simp [hcard], fun α' hα' β' hβ' hne k ↦ ?_⟩
  rcases Finset.mem_map.mp hα' with ⟨α, hα, rfl⟩
  rcases Finset.mem_map.mp hβ' with ⟨β, hβ, rfl⟩
  have hαβ : α ≠ β := fun heq ↦ hne (by subst heq; rfl)
  exact (τ k).injective.ne (hdiff α hα β hβ hαβ k)

/-- Permuting the parallel hyperplanes along each mode does not change the permanent. -/
theorem permanent_eq_of_perm_hyperplanes {d n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin n) R) (τ : Fin d → Equiv.Perm (Fin n)) :
    permanent (fun α ↦ A (fun k ↦ τ k (α k))) = A.permanent := by
  have hsymm : (Equiv.piCongrRight τ).symm = Equiv.piCongrRight fun k ↦ (τ k).symm := rfl
  refine permanent_comp_equiv A (Equiv.piCongrRight τ) (isDiagonal_map_piCongrRight τ) ?_
  rw [hsymm]
  exact isDiagonal_map_piCongrRight fun k ↦ (τ k).symm

private def diagOfPerms {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Finset (Fin (m + 1) → Fin n) :=
  Finset.univ.image fun i : Fin n ↦ (Fin.cons i (fun k ↦ σ k i) : Fin (m + 1) → Fin n)

private lemma cons_perm_injective {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n ↦ (Fin.cons i (fun k ↦ σ k i) : Fin (m + 1) → Fin n)) := by
  intro i j h
  simpa using congrFun h 0

private lemma diagOfPerms_mem_diagonals {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    diagOfPerms σ ∈ diagonals (m + 1) n := by
  refine mem_diagonals_iff.mpr ((isDiagonal_iff _).mpr ⟨?_, ?_⟩)
  · simp [diagOfPerms, Finset.card_image_of_injective _ (cons_perm_injective σ)]
  · intro α hα β hβ hne l
    rcases Finset.mem_image.mp hα with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hβ with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    refine Fin.cases ?_ (fun k ↦ ?_) l
    · simpa using hij
    · simpa using (σ k).injective.ne hij

private lemma diagOfPerms_injective {m n : ℕ} :
    Function.Injective (diagOfPerms (m := m) (n := n)) := by
  intro σ₁ σ₂ h
  funext k
  refine Equiv.ext fun i ↦ ?_
  have hmem :
      (Fin.cons i (fun l ↦ σ₁ l i) : Fin (m + 1) → Fin n) ∈ diagOfPerms σ₂ := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
  have hij : j = i := by simpa using congrFun hj 0
  subst hij
  simpa using (congrFun hj k.succ).symm

private lemma diagOfPerms_surjective {m n : ℕ} {D : Finset (Fin (m + 1) → Fin n)}
    (hD : D ∈ diagonals (m + 1) n) :
    ∃ σ : Fin m → Equiv.Perm (Fin n), diagOfPerms σ = D := by
  classical
  rcases (isDiagonal_iff D).mp (mem_diagonals_iff.mp hD) with ⟨hcard, hdiff⟩
  have hinj0 : Set.InjOn (fun α : Fin (m + 1) → Fin n ↦ α 0) D := by
    intro α hα β hβ h0
    by_contra hne
    exact hdiff α hα β hβ hne 0 h0
  have himg : D.image (fun α ↦ α 0) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj0, hcard, Fintype.card_fin]
  have hex : ∀ i : Fin n, ∃ α ∈ D, α 0 = i := fun i ↦ by
    have hi : i ∈ D.image (fun α ↦ α 0) := himg ▸ Finset.mem_univ i
    exact Finset.mem_image.mp hi
  let pick : Fin n → (Fin (m + 1) → Fin n) := fun i ↦ Classical.choose (hex i)
  have hpick_mem (i : Fin n) : pick i ∈ D := (Classical.choose_spec (hex i)).1
  have hpick_zero (i : Fin n) : pick i 0 = i := (Classical.choose_spec (hex i)).2
  have hpick_inj : Function.Injective pick := fun i j h ↦ by
    have h0 := congrFun h 0
    rwa [hpick_zero i, hpick_zero j] at h0
  have hcoord_inj (k : Fin m) : Function.Injective (fun i : Fin n ↦ pick i k.succ) := by
    intro i j h
    by_contra hij
    have hne : pick i ≠ pick j := fun heq ↦ hij (hpick_inj heq)
    exact hdiff (pick i) (hpick_mem i) (pick j) (hpick_mem j) hne k.succ h
  let σ : Fin m → Equiv.Perm (Fin n) := fun k ↦
    Equiv.ofBijective (fun i ↦ pick i k.succ) ((Finite.injective_iff_bijective).mp (hcoord_inj k))
  refine ⟨σ, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro α hα
    rcases Finset.mem_image.mp hα with ⟨i, -, rfl⟩
    have hcons : (Fin.cons i (fun k ↦ σ k i) : Fin (m + 1) → Fin n) = pick i := by
      funext l
      refine Fin.cases ?_ (fun k ↦ rfl) l
      exact (hpick_zero i).symm
    rw [hcons]
    exact hpick_mem i
  · rw [hcard, diagOfPerms, Finset.card_image_of_injective _ (cons_perm_injective σ),
      Finset.card_univ, Fintype.card_fin]

/-- For positive dimension `m + 1`, the multidimensional permanent equals the sum over `m`-tuples
of permutations in `Equiv.Perm (Fin n)`. -/
theorem permanent_succ_eq_sum_perm {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (m + 1) (Fin n) R) :
    A.permanent =
      ∑ σ : Fin m → Equiv.Perm (Fin n), ∏ i : Fin n, A (Fin.cons i (fun k ↦ σ k i)) := by
  rw [permanent_def]
  symm
  refine Finset.sum_bij (fun σ _ ↦ diagOfPerms σ) (fun σ _ ↦ diagOfPerms_mem_diagonals σ)
    (fun _ _ _ _ h ↦ diagOfPerms_injective h)
    (fun D hD ↦ by obtain ⟨σ, hσ⟩ := diagOfPerms_surjective hD; exact ⟨σ, Finset.mem_univ σ, hσ⟩)
    (fun σ _ ↦ ?_)
  rw [diagOfPerms, Finset.prod_image (fun i _ j _ h ↦ cons_perm_injective σ h)]

/-- For `d = 2`, the multidimensional permanent agrees with `Matrix.permanent`. -/
theorem permanent_two_eq_matrix_permanent {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix 2 (Fin n) R) :
    A.permanent = (Matrix.of fun i j : Fin n ↦ A ![i, j]).permanent := by
  rw [permanent_succ_eq_sum_perm]
  let e : (Fin 1 → Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin n) :=
    Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))
  rw [← Equiv.sum_comp e.symm, ← Matrix.permanent_transpose]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hcons : (Fin.cons i (fun k : Fin 1 ↦ e.symm τ k i) : Fin 2 → Fin n) = ![i, τ i] := by
    funext l
    fin_cases l <;> rfl
  rw [hcons]
  rfl

/-- For `d = 1`, the permanent of a `1`-dimensional hypermatrix is the product of its entries. -/
theorem permanent_one_eq_prod {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix 1 (Fin n) R) :
    A.permanent = ∏ i : Fin n, A (fun _ ↦ i) := by
  rw [permanent_succ_eq_sum_perm, Fintype.sum_unique]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg A ?_
  funext l
  rw [Fin.eq_zero l]
  rfl

/-- For order `n = 1`, the permanent of any hypermatrix equals its unique entry. -/
theorem permanent_order_one {d : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d (Fin 1) R) :
    A.permanent = A (fun _ ↦ 0) := by
  rw [permanent_def]
  have huniq : diagonals d 1 = {Finset.univ} := by
    ext D
    rw [mem_diagonals_iff, isDiagonal_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, -⟩
      exact Finset.eq_univ_of_card D (by simpa using hcard)
    · rintro rfl
      refine ⟨by simp, fun α _ β _ hne ↦ absurd (Subsingleton.elim α β) hne⟩
  rw [huniq, Finset.sum_singleton, Finset.univ_unique, Finset.prod_singleton]
  rfl

end PermanentBasic

/-! ### Section 2: `k`-planes, `k`-stochastic, and polystochastic hypermatrices -/

section Planes

/-- The `k`-plane finset obtained by fixing the coordinate subset `F : Finset (Fin d)` to
`x₀ : F → Fin n`. -/
def planeFinset {d n : ℕ} (F : Finset (Fin d)) (x₀ : F → Fin n) :
    Finset (Fin d → Fin n) :=
  Finset.univ.filter fun α ↦ ∀ p : F, α p.val = x₀ p

theorem planeFinset_def {d n : ℕ} (F : Finset (Fin d)) (x₀ : F → Fin n) :
    planeFinset F x₀ = Finset.univ.filter fun α ↦ ∀ p : F, α p.val = x₀ p := rfl

@[simp, grind =]
theorem mem_planeFinset_iff {d n : ℕ} {F : Finset (Fin d)} {x₀ : F → Fin n}
    {α : Fin d → Fin n} :
    α ∈ planeFinset F x₀ ↔ ∀ p : F, α p.val = x₀ p := by
  simp [planeFinset_def]

/-- A `k`-plane defined by fixing `F` has cardinality `n ^ (d - F.card)`. -/
theorem card_planeFinset {d n : ℕ} (F : Finset (Fin d)) (x₀ : F → Fin n) :
    (planeFinset F x₀).card = n ^ (d - F.card) := by
  let e : { α : Fin d → Fin n // α ∈ planeFinset F x₀ } ≃ ({ k : Fin d // k ∉ F } → Fin n) :=
    { toFun := fun α k ↦ α.val k.val
      invFun := fun β ↦ ⟨fun i ↦ if h : i ∈ F then x₀ ⟨i, h⟩ else β ⟨i, h⟩,
        mem_planeFinset_iff.mpr fun p ↦ by
          split_ifs with hp
          · rfl
          · exact absurd p.property hp⟩
      left_inv := fun α ↦ Subtype.ext <| funext fun i ↦ by
        dsimp
        split_ifs with hi
        · exact ((mem_planeFinset_iff.mp α.property) ⟨i, hi⟩).symm
        · rfl
      right_inv := fun β ↦ funext fun k ↦ by
        dsimp
        split_ifs with hk
        · exact absurd hk k.property
        · rfl }
  rw [← Fintype.card_coe (planeFinset F x₀), Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

private def extendPlaneCoord {d n : ℕ} {F : Finset (Fin d)} (x₀ : F → Fin n)
    (i₀ : Fin d) (y : Fin n) : ↥(insert i₀ F) → Fin n :=
  fun p ↦ if h : p.val = i₀ then y else x₀ ⟨p.val, (Finset.mem_insert.mp p.property).resolve_left h⟩

private lemma sum_planeFinset_insert {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Hypermatrix d (Fin n) R) {F : Finset (Fin d)} (x₀ : F → Fin n)
    {i₀ : Fin d} (hi₀ : i₀ ∉ F) :
    ∑ α ∈ planeFinset F x₀, A α =
      ∑ y : Fin n, ∑ α ∈ planeFinset (insert i₀ F) (extendPlaneCoord x₀ i₀ y), A α := by
  have hpart : planeFinset F x₀ =
      Finset.univ.biUnion fun y : Fin n ↦
        planeFinset (insert i₀ F) (extendPlaneCoord x₀ i₀ y) := by
    ext α
    simp only [mem_planeFinset_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hα
      refine ⟨α i₀, fun p ↦ ?_⟩
      dsimp [extendPlaneCoord]
      split_ifs with hp
      · rw [hp]
      · exact hα ⟨p.val, (Finset.mem_insert.mp p.property).resolve_left hp⟩
    · rintro ⟨y, hy⟩ p
      have hp_ne : p.val ≠ i₀ := fun heq ↦ hi₀ (heq ▸ p.property)
      have hval := hy ⟨p.val, Finset.mem_insert_of_mem p.property⟩
      dsimp [extendPlaneCoord] at hval
      split_ifs at hval with hp
      · exact absurd hp hp_ne
      · exact hval
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      fun y ↦ planeFinset (insert i₀ F) (extendPlaneCoord x₀ i₀ y) := by
    intro y₁ _ y₂ _ hne
    change Disjoint (planeFinset (insert i₀ F) (extendPlaneCoord x₀ i₀ y₁))
      (planeFinset (insert i₀ F) (extendPlaneCoord x₀ i₀ y₂))
    rw [Finset.disjoint_left]
    intro α h1 h2
    have e1 := (mem_planeFinset_iff.mp h1) ⟨i₀, Finset.mem_insert_self i₀ F⟩
    have e2 := (mem_planeFinset_iff.mp h2) ⟨i₀, Finset.mem_insert_self i₀ F⟩
    simp only [extendPlaneCoord, ↓reduceDIte] at e1 e2
    exact hne (e1.symm.trans e2)
  rw [hpart, Finset.sum_biUnion hdisj]

end Planes

section KStochastic

/-- An order-`d` hypermatrix `A` of order `n` is *`k`-stochastic* if `k ≤ d`, `A` is entrywise
nonnegative, and the sum of entries over every `k`-plane (fixing `d - k` coordinates) equals `1`. -/
def IsKStochastic {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (k : ℕ) (A : Hypermatrix d (Fin n) R) : Prop :=
  k ≤ d ∧ A.IsNonneg ∧
    ∀ (F : Finset (Fin d)), F.card = d - k → ∀ x₀ : F → Fin n, ∑ α ∈ planeFinset F x₀, A α = 1

theorem isKStochastic_def {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (k : ℕ) (A : Hypermatrix d (Fin n) R) :
    A.IsKStochastic k =
      (k ≤ d ∧ A.IsNonneg ∧
        ∀ (F : Finset (Fin d)), F.card = d - k → ∀ x₀ : F → Fin n,
          ∑ α ∈ planeFinset F x₀, A α = 1) := rfl

@[simp, grind =]
theorem isKStochastic_iff {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (k : ℕ) (A : Hypermatrix d (Fin n) R) :
    A.IsKStochastic k ↔
      k ≤ d ∧ A.IsNonneg ∧
        ∀ (F : Finset (Fin d)), F.card = d - k → ∀ x₀ : F → Fin n,
          ∑ α ∈ planeFinset F x₀, A α = 1 := Iff.rfl

/-- An order-`d` hypermatrix is *polystochastic* if it is `1`-stochastic (every line sum equals
`1`). -/
def IsPolystochastic {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (A : Hypermatrix d (Fin n) R) : Prop :=
  A.IsKStochastic 1

theorem isPolystochastic_def {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (A : Hypermatrix d (Fin n) R) :
    A.IsPolystochastic = A.IsKStochastic 1 := rfl

@[simp, grind =]
theorem isPolystochastic_iff {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R] [LE R]
    (A : Hypermatrix d (Fin n) R) :
    A.IsPolystochastic ↔ A.IsKStochastic 1 := Iff.rfl

private lemma planeFinset_fin_two_zero {n : ℕ} (A : Hypermatrix 2 (Fin n) ℝ) (i : Fin n) :
    let x₀ : ({(0 : Fin 2)} : Finset (Fin 2)) → Fin n := fun _ ↦ i
    ∑ α ∈ planeFinset {(0 : Fin 2)} x₀, A α = ∑ j : Fin n, A ![i, j] := by
  intro x₀
  refine Finset.sum_bij (fun α _ ↦ α 1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro α hα β hβ h1
    have hα0 : α 0 = i := (mem_planeFinset_iff.mp hα) ⟨0, Finset.mem_singleton_self 0⟩
    have hβ0 : β 0 = i := (mem_planeFinset_iff.mp hβ) ⟨0, Finset.mem_singleton_self 0⟩
    funext l
    fin_cases l
    · exact hα0.trans hβ0.symm
    · exact h1
  · intro j _
    refine ⟨![i, j], mem_planeFinset_iff.mpr fun p ↦ ?_, rfl⟩
    have hp0 : p.val = 0 := Finset.mem_singleton.mp p.property
    simp [hp0, x₀]
  · intro α hα
    have hα0 : α 0 = i := (mem_planeFinset_iff.mp hα) ⟨0, Finset.mem_singleton_self 0⟩
    refine congrArg A ?_
    funext l
    fin_cases l
    · exact hα0
    · rfl

private lemma planeFinset_fin_two_one {n : ℕ} (A : Hypermatrix 2 (Fin n) ℝ) (j : Fin n) :
    let x₀ : ({(1 : Fin 2)} : Finset (Fin 2)) → Fin n := fun _ ↦ j
    ∑ α ∈ planeFinset {(1 : Fin 2)} x₀, A α = ∑ i : Fin n, A ![i, j] := by
  intro x₀
  refine Finset.sum_bij (fun α _ ↦ α 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro α hα β hβ h0
    have hα1 : α 1 = j := (mem_planeFinset_iff.mp hα) ⟨1, Finset.mem_singleton_self 1⟩
    have hβ1 : β 1 = j := (mem_planeFinset_iff.mp hβ) ⟨1, Finset.mem_singleton_self 1⟩
    funext l
    fin_cases l
    · exact h0
    · exact hα1.trans hβ1.symm
  · intro i _
    refine ⟨![i, j], mem_planeFinset_iff.mpr fun p ↦ ?_, rfl⟩
    have hp1 : p.val = 1 := Finset.mem_singleton.mp p.property
    simp [hp1, x₀]
  · intro α hα
    have hα1 : α 1 = j := (mem_planeFinset_iff.mp hα) ⟨1, Finset.mem_singleton_self 1⟩
    refine congrArg A ?_
    funext l
    fin_cases l
    · rfl
    · exact hα1

/-- A `2`-dimensional real hypermatrix is polystochastic if and only if its corresponding matrix
belongs to `doublyStochastic ℝ (Fin n)`. -/
theorem isPolystochastic_two_iff_mem_doublyStochastic {n : ℕ}
    (A : Hypermatrix 2 (Fin n) ℝ) :
    A.IsPolystochastic ↔ Matrix.of (fun i j : Fin n ↦ A ![i, j]) ∈ doublyStochastic ℝ (Fin n) := by
  rw [isPolystochastic_iff, isKStochastic_iff, mem_doublyStochastic_iff_sum]
  constructor
  · rintro ⟨-, hnn, hsum⟩
    refine ⟨fun i j ↦ (isNonneg_iff A).mp hnn ![i, j], fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Matrix.of_apply, planeFinset_fin_two_zero] using
        hsum {0} (by decide) (fun _ ↦ i)
    · simpa [Matrix.of_apply, planeFinset_fin_two_one] using
        hsum {1} (by decide) (fun _ ↦ j)
  · rintro ⟨hnn, hrow, hcol⟩
    refine ⟨by decide, (isNonneg_iff A).mpr fun α ↦ ?_, fun F hF x₀ ↦ ?_⟩
    · have hα : α = ![α 0, α 1] := by funext l; fin_cases l <;> rfl
      rw [hα]
      exact hnn (α 0) (α 1)
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hF
      subst hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · have hx : x₀ = fun _ ↦ x₀ ⟨0, Finset.mem_singleton_self 0⟩ := funext fun p ↦ by
          have hp : p = ⟨0, Finset.mem_singleton_self 0⟩ :=
            Subtype.ext (Finset.mem_singleton.mp p.property)
          rw [hp]
        rw [hx, planeFinset_fin_two_zero]
        exact hrow _
      · have hx : x₀ = fun _ ↦ x₀ ⟨1, Finset.mem_singleton_self 1⟩ := funext fun p ↦ by
          have hp : p = ⟨1, Finset.mem_singleton_self 1⟩ :=
            Subtype.ext (Finset.mem_singleton.mp p.property)
          rw [hp]
        rw [hx, planeFinset_fin_two_one]
        exact hcol _

/-- Every `r`-plane (`k ≤ r ≤ d`) of a `k`-stochastic real hypermatrix of order `n` has sum
`n ^ (r - k)`. -/
theorem IsKStochastic.sum_planeFinset {d n k r : ℕ} {A : Hypermatrix d (Fin n) ℝ}
    (hA : A.IsKStochastic k) (hkr : k ≤ r) (hrd : r ≤ d) {F : Finset (Fin d)}
    (hF : F.card = d - r) (x₀ : F → Fin n) :
    ∑ α ∈ planeFinset F x₀, A α = (n : ℝ) ^ (r - k) := by
  induction r, hkr using Nat.le_induction generalizing F with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    exact ((isKStochastic_iff k A).mp hA).2.2 F hF x₀
  | succ r hkr ih =>
    have hlt : F.card < (Finset.univ : Finset (Fin d)).card := by
      rw [hF, Finset.card_univ, Fintype.card_fin]
      omega
    have hnsub : ¬ Finset.univ ⊆ F := fun hsub ↦
      Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt
    obtain ⟨i₀, -, hi₀⟩ := Finset.not_subset.mp hnsub
    have hcard' : (insert i₀ F).card = d - r := by
      rw [Finset.card_insert_of_notMem hi₀, hF]
      omega
    rw [sum_planeFinset_insert A x₀ hi₀]
    have hterm : ∀ y : Fin n,
        ∑ α ∈ planeFinset (insert i₀ F) (extendPlaneCoord x₀ i₀ y), A α = (n : ℝ) ^ (r - k) :=
      fun y ↦ ih (Nat.le_of_succ_le hrd) hcard' (extendPlaneCoord x₀ i₀ y)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show r + 1 - k = r - k + 1 by omega, pow_succ']

/-- Rescaling a `k`-stochastic hypermatrix (`1 ≤ n`, `k < d`) by `(n : ℝ)⁻¹` produces a
`(k + 1)`-stochastic hypermatrix. -/
theorem IsKStochastic.smul_inv_card {d n k : ℕ} {A : Hypermatrix d (Fin n) ℝ}
    (hA : A.IsKStochastic k) (hn : 1 ≤ n) (hkd : k < d) :
    ((n : ℝ)⁻¹ • A).IsKStochastic (k + 1) := by
  refine (isKStochastic_iff (k + 1) _).mpr ⟨Nat.succ_le_of_lt hkd, ?_, ?_⟩
  · exact IsNonneg.smul (inv_nonneg.mpr (Nat.cast_nonneg n)) ((isKStochastic_iff k A).mp hA).2.1
  · intro F hF x₀
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hA.sum_planeFinset (Nat.le_succ k) (Nat.succ_le_of_lt hkd) hF x₀,
      show k + 1 - k = 1 by omega, pow_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hn0

/-- The all-ones hypermatrix `allOnesTensor d (Fin n)` over `ℝ` is `0`-stochastic. -/
theorem isKStochastic_zero_allOnesTensor (d n : ℕ) :
    (allOnesTensor d (Fin n) : Hypermatrix d (Fin n) ℝ).IsKStochastic 0 := by
  refine (isKStochastic_iff 0 _).mpr ⟨Nat.zero_le d, isNonneg_allOnesTensor d (Fin n), ?_⟩
  intro F hF x₀
  simp only [allOnesTensor_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_planeFinset, Nat.sub_zero] at *
  have hFd : d - F.card = 0 := by omega
  simp [hFd]

/-- For `1 ≤ d` and `1 ≤ n`, the uniform hypermatrix `(n : ℝ)⁻¹ • allOnesTensor d (Fin n)` is
polystochastic. -/
theorem isPolystochastic_uniform {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n : ℝ)⁻¹ • (allOnesTensor d (Fin n) : Hypermatrix d (Fin n) ℝ)).IsPolystochastic :=
  (isPolystochastic_iff _).mpr ((isKStochastic_zero_allOnesTensor d n).smul_inv_card hn hd)

end KStochastic

/-! ### Section 3: Polystochastic Permanent Conjecture, base cases, and sharpness -/

section ConjectureAndCases

/-- **The Polystochastic Permanent Conjecture** (Taranenko 2016, generalizing Ryser 1967 and
Wanless 2011): for every dimension `d ≥ 2` and order `n ≥ 1` such that `n` is odd or `d` is even,
every polystochastic real hypermatrix of dimension `d` and order `n` has strictly positive
permanent. -/
def PolystochasticPermanentConjecture : Prop :=
  ∀ (d n : ℕ), 2 ≤ d → 1 ≤ n → (Odd n ∨ Even d) →
    ∀ A : Hypermatrix d (Fin n) ℝ, A.IsPolystochastic → 0 < A.permanent

theorem polystochasticPermanentConjecture_def :
    PolystochasticPermanentConjecture =
      ∀ (d n : ℕ), 2 ≤ d → 1 ≤ n → (Odd n ∨ Even d) →
        ∀ A : Hypermatrix d (Fin n) ℝ, A.IsPolystochastic → 0 < A.permanent := rfl

@[simp, grind =]
theorem polystochasticPermanentConjecture_iff :
    PolystochasticPermanentConjecture ↔
      ∀ (d n : ℕ), 2 ≤ d → 1 ≤ n → (Odd n ∨ Even d) →
        ∀ A : Hypermatrix d (Fin n) ℝ, A.IsPolystochastic → 0 < A.permanent := Iff.rfl

/-- Characterization of positive permanent for `1`-dimensional polystochastic hypermatrices:
`0 < A.permanent` holds if and only if every entry of `A` is strictly positive. -/
theorem permanent_pos_of_isPolystochastic_one_iff {n : ℕ}
    {A : Hypermatrix 1 (Fin n) ℝ} (hA : A.IsPolystochastic) :
    0 < A.permanent ↔ ∀ α : Fin 1 → Fin n, 0 < A α := by
  have hnn : ∀ i : Fin n, 0 ≤ A (fun _ ↦ i) := fun i ↦
    (isNonneg_iff A).mp ((isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA)).2.1 _
  rw [permanent_one_eq_prod]
  constructor
  · intro hpos α
    have hα : α = fun _ ↦ α 0 := funext fun l ↦ by rw [Fin.eq_zero l]
    rw [hα]
    by_contra hle
    push Not at hle
    have h0 : A (fun _ ↦ α 0) = 0 := le_antisymm hle (hnn (α 0))
    have hprod0 : ∏ i : Fin n, A (fun _ ↦ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (α 0)) h0
    linarith
  · intro hpos
    exact Finset.prod_pos fun i _ ↦ hpos (fun _ ↦ i)

/-- Every strictly positive `1`-dimensional polystochastic hypermatrix has positive permanent. -/
theorem permanent_pos_of_isPolystochastic_one_of_pos {n : ℕ}
    {A : Hypermatrix 1 (Fin n) ℝ} (hA : A.IsPolystochastic)
    (hpos : ∀ α : Fin 1 → Fin n, 0 < A α) : 0 < A.permanent :=
  (permanent_pos_of_isPolystochastic_one_iff hA).mpr hpos

/-- For `d = 1` and any order `n ≥ 2` (in particular for odd `n = 3`), there exists a
polystochastic hypermatrix with permanent `0`, showing that `2 ≤ d` is necessary in
`PolystochasticPermanentConjecture`. -/
theorem exists_isPolystochastic_one_permanent_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Hypermatrix 1 (Fin n) ℝ, A.IsPolystochastic ∧ A.permanent = 0 := by
  let zeroFin : Fin n := ⟨0, by omega⟩
  let oneFin : Fin n := ⟨1, by omega⟩
  let A : Hypermatrix 1 (Fin n) ℝ := fun α ↦ if α 0 = zeroFin then 1 else 0
  have h01 : zeroFin ≠ oneFin := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [zeroFin, oneFin] at hval
  refine ⟨A, (isPolystochastic_iff A).mpr ((isKStochastic_iff 1 A).mpr ⟨le_rfl, ?_, ?_⟩), ?_⟩
  · refine (isNonneg_iff A).mpr fun α ↦ ?_
    dsimp [A]
    split_ifs <;> norm_num
  · intro F hF x₀
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
    subst hFe
    have hpf : planeFinset (∅ : Finset (Fin 1)) x₀ = Finset.univ := by
      ext α
      simp [mem_planeFinset_iff]
    rw [hpf]
    have hsum : ∑ α : Fin 1 → Fin n, A α = ∑ i : Fin n, A (fun _ ↦ i) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) A (fun i ↦ A (fun _ ↦ i))
        fun α ↦ congrArg A (funext fun l ↦ by rw [Fin.eq_zero l])
    rw [hsum, Finset.sum_eq_single zeroFin]
    · simp [A]
    · intro i _ hi0
      simp [A, hi0]
    · exact fun h ↦ absurd (Finset.mem_univ zeroFin) h
  · rw [permanent_one_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ oneFin) (by simp [A, h01.symm])

/-- **Base case `d = 2`** (via Hall's Marriage Theorem on doubly stochastic matrices): every
`2`-dimensional polystochastic real hypermatrix has strictly positive permanent. -/
theorem permanent_pos_of_isPolystochastic_two {n : ℕ}
    {A : Hypermatrix 2 (Fin n) ℝ} (hA : A.IsPolystochastic) : 0 < A.permanent := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦ A ![i, j]
  have hM : M ∈ doublyStochastic ℝ (Fin n) :=
    (isPolystochastic_two_iff_mem_doublyStochastic A).mp hA
  have hnonneg : ∀ i j : Fin n, 0 ≤ M i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hM
  have hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = 1 := sum_row_of_mem_doublyStochastic hM
  have hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = 1 := sum_col_of_mem_doublyStochastic hM
  let t : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ 0 < M i j
  have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    have hsum_eq : (s.card : ℝ) = ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j := by
      have hcard_sum : (s.card : ℝ) = ∑ i ∈ s, ∑ j : Fin n, M i j := by
        simp [hrow]
      rw [hcard_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_
      have hjti : j ∉ t i := fun hmem ↦ hjnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjti
      exact le_antisymm hjti (hnonneg i j)
    have hcomm : ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j = ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j :=
      Finset.sum_comm
    have hsum_le : (s.card : ℝ) ≤ ((s.biUnion t).card : ℝ) := by
      rw [hsum_eq, hcomm]
      calc ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j
          ≤ ∑ j ∈ s.biUnion t, ∑ i : Fin n, M i j := by
            refine Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ hnonneg i j
        _ = ∑ _j ∈ s.biUnion t, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hcol j
        _ = ((s.biUnion t).card : ℝ) := by simp
    exact Nat.cast_le.mp hsum_le
  obtain ⟨f, hfinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
  have hσ_pos : ∀ i : Fin n, 0 < M i (σ i) := fun i ↦ by
    have hi := hmem i
    simpa [t, σ] using hi
  rw [permanent_two_eq_matrix_permanent, ← Matrix.permanent_transpose, Matrix.permanent]
  exact Finset.sum_pos'
    (fun τ _ ↦ Finset.prod_nonneg fun i _ ↦ hnonneg i (τ i))
    ⟨σ, Finset.mem_univ σ, Finset.prod_pos fun i _ ↦ hσ_pos i⟩

/-- **Base case `n = 1`**: every polystochastic hypermatrix of order `1` has permanent `1 > 0`. -/
theorem permanent_pos_of_isPolystochastic_order_one {d : ℕ}
    {A : Hypermatrix d (Fin 1) ℝ} (hA : A.IsPolystochastic) : 0 < A.permanent := by
  rcases (isKStochastic_iff 1 A).mp ((isPolystochastic_iff A).mp hA) with ⟨hd, -, hsum⟩
  let zeroD : Fin d := ⟨0, by omega⟩
  have hF : (Finset.univ.erase zeroD).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsingle :
      planeFinset (Finset.univ.erase zeroD) (fun _ ↦ (0 : Fin 1)) = {fun _ ↦ (0 : Fin 1)} := by
    ext α
    rw [mem_planeFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun i ↦ Subsingleton.elim (α i) 0, fun h p ↦ by simp [h]⟩
  have heq1 : A (fun _ ↦ 0) = 1 := by
    have h := hsum (Finset.univ.erase zeroD) hF (fun _ ↦ 0)
    rwa [hsingle, Finset.sum_singleton] at h
  rw [permanent_order_one, heq1]
  exact zero_lt_one

/-- **Sharpness witness (`d = 3`, `n = 2`)**: the parity `(0, 1)`-hypermatrix of dimension `3`
and order `2` is polystochastic with permanent `0`, showing that `Odd n ∨ Even d` cannot be
dropped from `PolystochasticPermanentConjecture`. -/
theorem exists_isPolystochastic_permanent_eq_zero_fin_three_two :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ, A.IsPolystochastic ∧ A.permanent = 0 := by
  let A : Hypermatrix 3 (Fin 2) ℝ := fun α ↦ if α 0 + α 1 + α 2 = 0 then 1 else 0
  refine ⟨A, (isPolystochastic_iff A).mpr ((isKStochastic_iff 1 A).mpr ⟨by decide, ?_, ?_⟩), ?_⟩
  · refine (isNonneg_iff A).mpr fun α ↦ ?_
    dsimp [A]
    split_ifs <;> norm_num
  · intro F hF x₀
    have hcard : F.card = 2 := by simpa using hF
    have hex : ∃ k₀ : Fin 3, k₀ ∉ F := by
      by_contra hnone
      push Not at hnone
      have hsub : Finset.univ ⊆ F := fun k _ ↦ hnone k
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨k₀, hk₀⟩ := hex
    have hcard_ins : (insert k₀ F).card = 3 := by
      rw [Finset.card_insert_of_notMem hk₀, hcard]
    have hins : insert k₀ F = Finset.univ := Finset.eq_univ_of_card _ hcard_ins
    have hmem_other : ∀ k : Fin 3, k ≠ k₀ → k ∈ F := fun k hne ↦ by
      have hk : k ∈ insert k₀ F := hins ▸ Finset.mem_univ k
      exact (Finset.mem_insert.mp hk).resolve_left hne
    let fixVal : Fin 3 → Fin 2 := fun k ↦
      if hk : k = k₀ then 0 else x₀ ⟨k, hmem_other k hk⟩
    let target : Fin 2 := -(fixVal 0 + fixVal 1 + fixVal 2)
    let α₀ : Fin 3 → Fin 2 := fun k ↦ if k = k₀ then target else fixVal k
    have hα₀_mem : α₀ ∈ planeFinset F x₀ := by
      refine mem_planeFinset_iff.mpr fun p ↦ ?_
      have hpne : p.val ≠ k₀ := fun h ↦ hk₀ (h ▸ p.property)
      simp [α₀, fixVal, hpne]
    have hsum_α₀ : α₀ 0 + α₀ 1 + α₀ 2 = 0 := by
      have hk012 : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 := by omega
      rcases hk012 with rfl | rfl | rfl <;> (dsimp [α₀, target, fixVal]; abel)
    rw [Finset.sum_eq_single α₀]
    · simp [A, hsum_α₀]
    · intro β hβ hne
      have hβk : β k₀ ≠ α₀ k₀ := by
        intro hkeq
        apply hne
        funext k
        by_cases hk : k = k₀
        · subst hk; exact hkeq
        · have hkF : k ∈ F := hmem_other k hk
          have e1 := (mem_planeFinset_iff.mp hβ) ⟨k, hkF⟩
          have e2 := (mem_planeFinset_iff.mp hα₀_mem) ⟨k, hkF⟩
          exact e1.trans e2.symm
      have hcoord_eq : ∀ k : Fin 3, k ≠ k₀ → β k = α₀ k := fun k hk ↦ by
        have hkF : k ∈ F := hmem_other k hk
        exact ((mem_planeFinset_iff.mp hβ) ⟨k, hkF⟩).trans
          ((mem_planeFinset_iff.mp hα₀_mem) ⟨k, hkF⟩).symm
      have hdiff_sum : β 0 + β 1 + β 2 ≠ α₀ 0 + α₀ 1 + α₀ 2 := by
        intro heq
        apply hβk
        have hk012 : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 := by omega
        rcases hk012 with rfl | rfl | rfl
        · rw [hcoord_eq 1 (by decide), hcoord_eq 2 (by decide)] at heq
          exact add_right_cancel (add_right_cancel heq)
        · rw [hcoord_eq 0 (by decide), hcoord_eq 2 (by decide)] at heq
          exact add_left_cancel (add_right_cancel heq)
        · rw [hcoord_eq 0 (by decide), hcoord_eq 1 (by decide)] at heq
          exact add_left_cancel heq
      rw [hsum_α₀] at hdiff_sum
      simp [A, hdiff_sum]
    · intro hnot
      exact absurd hα₀_mem hnot
  · rw [permanent_def]
    refine Finset.sum_eq_zero fun D hD ↦ ?_
    rcases (isDiagonal_iff D).mp (mem_diagonals_iff.mp hD) with ⟨hcard, hdiff⟩
    have hnonempty : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨α, hα⟩ := hnonempty
    have hcard_erase : (D.erase α).card = 1 := by
      rw [Finset.card_erase_of_mem hα, hcard]
    obtain ⟨β, hβ_eq⟩ := Finset.card_eq_one.mp hcard_erase
    have hβ_erase : β ∈ D.erase α := hβ_eq ▸ Finset.mem_singleton_self β
    have hne : β ≠ α := (Finset.mem_erase.mp hβ_erase).1
    have hβ : β ∈ D := (Finset.mem_erase.mp hβ_erase).2
    have hfin2_sum : ∀ x y : Fin 2, x ≠ y → x + y = 1 := by decide
    have hs0 := hfin2_sum (α 0) (β 0) (hdiff α hα β hβ hne.symm 0)
    have hs1 := hfin2_sum (α 1) (β 1) (hdiff α hα β hβ hne.symm 1)
    have hs2 := hfin2_sum (α 2) (β 2) (hdiff α hα β hβ hne.symm 2)
    have htot : (α 0 + α 1 + α 2) + (β 0 + β 1 + β 2) = 1 := by
      calc (α 0 + α 1 + α 2) + (β 0 + β 1 + β 2)
          = (α 0 + β 0) + (α 1 + β 1) + (α 2 + β 2) := by abel
        _ = 1 + 1 + 1 := by rw [hs0, hs1, hs2]
        _ = 1 := by decide
    have hzero : A α = 0 ∨ A β = 0 := by
      by_cases hα0 : α 0 + α 1 + α 2 = 0
      · right
        have hβ0 : β 0 + β 1 + β 2 ≠ 0 := by
          intro hb
          rw [hα0, hb, zero_add] at htot
          exact absurd htot (by decide)
        simp [A, hβ0]
      · left
        simp [A, hα0]
    rcases hzero with hzero | hzero
    · exact Finset.prod_eq_zero hα hzero
    · exact Finset.prod_eq_zero hβ hzero

end ConjectureAndCases

end Hypermatrix
