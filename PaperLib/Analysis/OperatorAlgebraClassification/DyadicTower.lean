module

public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixPerturbation
public import PaperLib.Analysis.OperatorAlgebraClassification.PopaExhaustion

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Canonical Dyadic Matrix-Unit Tower in an Injective Type $\mathrm{II}_1$ Factor

This module proves the dyadic AFD tower theorem for a separable injective Type $\mathrm{II}_1$
factor $(M, D)$ with unique faithful normal tracial state $\tau$:
1. Pure matrix doubling (`matrixDoubling`, `matrixDoublingIter`) and associative matrix-unit
   coarsening (`coarsenMatrixUnitsLe`).
2. Dyadic refinement of Popa's exhaustion (`exists_dyadic_matrixUnits_approx`).
3. Inductive Glimm alignment yielding a $\|\cdot\|_2$-dense canonical dyadic tower
   `E : ∀ k, Fin (2 ^ k) → Fin (2 ^ k) → M` (`exists_canonical_dyadic_tower`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal Matrix
open TopologicalSpace

namespace VonNeumannAlgebra

section DyadicMatrixUnits

/-- Canonical product equivalence `Fin (2 ^ k) × Fin (2 ^ s) ≃ Fin (2 ^ (k + s))` preserving
lexicographic indices `a * 2 ^ s + t`. -/
def dyadicEquiv (k s : ℕ) : Fin (2 ^ k) × Fin (2 ^ s) ≃ Fin (2 ^ (k + s)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 k s).symm)

@[simp] lemma dyadicEquiv_val (k s : ℕ) (a : Fin (2 ^ k)) (t : Fin (2 ^ s)) :
    (dyadicEquiv k s (a, t)).val = a.val * 2 ^ s + t.val := by
  simp [dyadicEquiv, finProdFinEquiv]; ring

/-- Canonical block-diagonal doubling map
`Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ`
sending `X ↦ X ⊗ I₂`. -/
def matrixDoubling (k : ℕ) (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ :=
  Matrix.of fun i j ↦
    let pi := (dyadicEquiv k 1).symm i
    let pj := (dyadicEquiv k 1).symm j
    if pi.2 = pj.2 then X pi.1 pj.1 else 0

/-- Entry formula for the doubled matrix `matrixDoubling k X` at indices `(i, j)`. -/
@[simp] theorem matrixDoubling_apply (k : ℕ) (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (i j : Fin (2 ^ (k + 1))) :
    matrixDoubling k X i j =
      if ((dyadicEquiv k 1).symm i).2 = ((dyadicEquiv k 1).symm j).2 then
        X ((dyadicEquiv k 1).symm i).1 ((dyadicEquiv k 1).symm j).1
      else 0 :=
  rfl

/-- Iterated canonical doubling `k ↦ k + s`. -/
def matrixDoublingIter : (k s : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ →
    Matrix (Fin (2 ^ (k + s))) (Fin (2 ^ (k + s))) ℂ
  | _, 0, X => X
  | k, s + 1, X => matrixDoubling (k + s) (matrixDoublingIter k s X)

lemma matrixDoublingIter_compat {α : Type*}
    (φ : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ → α)
    (hcompat : ∀ k X, φ (k + 1) (matrixDoubling k X) = φ k X)
    (k s : ℕ) (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    φ (k + s) (matrixDoublingIter k s X) = φ k X := by
  induction s with
  | zero => rfl
  | succ s ih => exact (hcompat (k + s) (matrixDoublingIter k s X)).trans ih

/-- Coarsen a `2 ^ d × 2 ^ d` matrix-unit system to a `2 ^ k × 2 ^ k` system for any `k ≤ d`. -/
def coarsenMatrixUnitsLe {A : Type*} [AddCommMonoid A] {k d : ℕ} (h : k ≤ d)
    (E : Fin (2 ^ d) → Fin (2 ^ d) → A) : Fin (2 ^ k) → Fin (2 ^ k) → A :=
  fun a b ↦ ∑ t : Fin (2 ^ (d - k)),
    E (finCongr (by rw [Nat.add_sub_of_le h]) (dyadicEquiv k (d - k) (a, t)))
      (finCongr (by rw [Nat.add_sub_of_le h]) (dyadicEquiv k (d - k) (b, t)))

@[simp] lemma coarsenMatrixUnitsLe_refl {A : Type*} [AddCommMonoid A] (k : ℕ)
    (E : Fin (2 ^ k) → Fin (2 ^ k) → A) :
    coarsenMatrixUnitsLe (le_refl k) E = E := by
  funext a b
  dsimp only [coarsenMatrixUnitsLe]
  let t0 : Fin (2 ^ (k - k)) := ⟨0, by positivity⟩
  rw [Finset.sum_eq_single t0]
  · congr 1 <;>
    · apply Fin.ext
      simp [dyadicEquiv_val, t0]
  · intro t _ ht
    exfalso; apply ht; apply Fin.ext
    have h1 : 2 ^ (k - k) = 1 := by rw [Nat.sub_self, pow_zero]
    have hlt : t.val < 1 := lt_of_lt_of_eq t.isLt h1
    change t.val = 0
    omega
  · intro h; exact absurd (Finset.mem_univ t0) h

lemma coarsenMatrixUnitsLe_trans {A : Type*} [AddCommMonoid A] {k m d : ℕ}
    (h1 : k ≤ m) (h2 : m ≤ d) (E : Fin (2 ^ d) → Fin (2 ^ d) → A) :
    coarsenMatrixUnitsLe h1 (coarsenMatrixUnitsLe h2 E) =
      coarsenMatrixUnitsLe (h1.trans h2) E := by
  funext a b
  dsimp only [coarsenMatrixUnitsLe]
  have hsub : (m - k) + (d - m) = d - k := by omega
  let e : Fin (2 ^ (m - k)) × Fin (2 ^ (d - m)) ≃ Fin (2 ^ (d - k)) :=
    (dyadicEquiv (m - k) (d - m)).trans (finCongr (by rw [hsub]))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hid : ∀ x : Fin (2 ^ k),
      (x.val * 2 ^ (m - k) + t₁.val) * 2 ^ (d - m) + t₂.val =
        x.val * 2 ^ (d - k) + (t₁.val * 2 ^ (d - m) + t₂.val) := fun x ↦ by
    have hpow : 2 ^ (m - k) * 2 ^ (d - m) = 2 ^ (d - k) := by rw [← pow_add, hsub]
    calc (x.val * 2 ^ (m - k) + t₁.val) * 2 ^ (d - m) + t₂.val
        = x.val * (2 ^ (m - k) * 2 ^ (d - m)) + (t₁.val * 2 ^ (d - m) + t₂.val) := by ring
      _ = x.val * 2 ^ (d - k) + (t₁.val * 2 ^ (d - m) + t₂.val) := by rw [hpow]
  congr 1 <;>
  · apply Fin.ext
    simp only [Fin.val_cast, finCongr_apply, dyadicEquiv_val, e, Equiv.trans_apply]
    exact hid _

lemma coarsenMatrixUnitsLe_star {A : Type*} [NonUnitalSemiring A] [StarRing A]
    {k d : ℕ} (h : k ≤ d) {E : Fin (2 ^ d) → Fin (2 ^ d) → A}
    (hE_star : ∀ i j, star (E i j) = E j i) (a b : Fin (2 ^ k)) :
    star (coarsenMatrixUnitsLe h E a b) = coarsenMatrixUnitsLe h E b a := by
  dsimp only [coarsenMatrixUnitsLe]
  rw [star_sum]
  exact Finset.sum_congr rfl fun t _ ↦ hE_star _ _

lemma coarsenMatrixUnitsLe_mul {A : Type*} [NonUnitalSemiring A]
    {k d : ℕ} (h : k ≤ d) {E : Fin (2 ^ d) → Fin (2 ^ d) → A}
    (hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (a b c e : Fin (2 ^ k)) :
    coarsenMatrixUnitsLe h E a b * coarsenMatrixUnitsLe h E c e =
      if b = c then coarsenMatrixUnitsLe h E a e else 0 := by
  dsimp only [coarsenMatrixUnitsLe]
  rw [Finset.sum_mul]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single t]
    · rw [hE_mul]; simp only [↓reduceIte]
    · intro t' _ ht'
      rw [hE_mul]
      have hne : finCongr (by rw [Nat.add_sub_of_le h]) (dyadicEquiv k (d - k) (b, t)) ≠
          finCongr (by rw [Nat.add_sub_of_le h]) (dyadicEquiv k (d - k) (b, t')) := by
        intro heq
        have h1 := (dyadicEquiv k (d - k)).injective ((finCongr _).injective heq)
        exact ht' (Prod.mk.inj h1).2.symm
      simp only [hne, ↓reduceIte]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · simp only [hbc, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [hE_mul]
    have hne : finCongr (by rw [Nat.add_sub_of_le h]) (dyadicEquiv k (d - k) (b, t)) ≠
        finCongr (by rw [Nat.add_sub_of_le h]) (dyadicEquiv k (d - k) (c, t')) := by
      intro heq
      have h1 := (dyadicEquiv k (d - k)).injective ((finCongr _).injective heq)
      exact hbc (Prod.mk.inj h1).1
    simp only [hne, ↓reduceIte]

lemma coarsenMatrixUnitsLe_sum {A : Type*} [AddCommMonoid A] {k d : ℕ} (h : k ≤ d)
    {E : Fin (2 ^ d) → Fin (2 ^ d) → A} {one : A} (hE_sum : ∑ i : Fin (2 ^ d), E i i = one) :
    ∑ a : Fin (2 ^ k), coarsenMatrixUnitsLe h E a a = one := by
  dsimp only [coarsenMatrixUnitsLe]
  let e : Fin (2 ^ k) × Fin (2 ^ (d - k)) ≃ Fin (2 ^ d) :=
    (dyadicEquiv k (d - k)).trans (finCongr (by rw [Nat.add_sub_of_le h]))
  rw [← hE_sum, ← Equiv.sum_comp e (fun i ↦ E i i), Fintype.sum_prod_type]
  rfl

lemma matrixUnitsMap_matrixDoubling {A : Type*} [NonUnitalCStarAlgebra A]
    (k : ℕ) (E : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → A)
    (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    matrixUnitsMap E (matrixDoubling k X) =
      matrixUnitsMap (coarsenMatrixUnitsLe (Nat.le_succ k) E) X := by
  rw [matrixUnitsMap_eq, matrixUnitsMap_eq]
  dsimp only [matrixDoubling, coarsenMatrixUnitsLe]
  rw [← Equiv.sum_comp (dyadicEquiv k 1)]
  simp_rw [← Equiv.sum_comp (dyadicEquiv k 1)]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.smul_sum]
  have h1 : ∀ t₁ : Fin (2 ^ 1),
      ∑ t₂ : Fin (2 ^ 1), (if t₁ = t₂ then X a b else 0) •
        E (dyadicEquiv k 1 (a, t₁)) (dyadicEquiv k 1 (b, t₂)) =
      X a b • E (dyadicEquiv k 1 (a, t₁)) (dyadicEquiv k 1 (b, t₁)) := fun t₁ ↦ by
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte]
    · intro t₂ _ ht₂; simp [Ne.symm ht₂]
    · intro h; exact absurd (Finset.mem_univ t₁) h
  simp_rw [h1]
  have hsub : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
  let e1 : Fin (2 ^ 1) ≃ Fin (2 ^ (k + 1 - k)) := finCongr (by rw [hsub])
  rw [← Equiv.sum_comp e1]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  congr 1 <;>
  · apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, dyadicEquiv_val, e1, hsub]

lemma matrixUnitsMap_finCongr {A : Type*} [NonUnitalCStarAlgebra A] {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (E : Fin N₂ → Fin N₂ → A) (B : Matrix (Fin N₂) (Fin N₂) ℂ) :
    matrixUnitsMap (fun i j : Fin N₁ ↦ E (finCongr h i) (finCongr h j))
      (B.reindex (finCongr h).symm (finCongr h).symm) = matrixUnitsMap E B := by
  rw [matrixUnitsMap_eq, matrixUnitsMap_eq]
  rw [← Equiv.sum_comp (finCongr h).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp (finCongr h).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.reindex_apply]

lemma matrixUnits_reindex_props {A : Type*} [NonUnitalCStarAlgebra A]
    {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) {one : A}
    {E : Fin N₂ → Fin N₂ → A}
    (hstar : ∀ i j, star (E i j) = E j i)
    (hmul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (hsum : ∑ i : Fin N₂, E i i = one) :
    (∀ i j, star (E (e i) (e j)) = E (e j) (e i)) ∧
    (∀ i j p q, E (e i) (e j) * E (e p) (e q) = if j = p then E (e i) (e q) else 0) ∧
    (∑ i : Fin N₁, E (e i) (e i) = one) ∧
    (∀ B : Matrix (Fin N₂) (Fin N₂) ℂ,
      matrixUnitsMap (fun i j ↦ E (e i) (e j)) (B.reindex e.symm e.symm) =
        matrixUnitsMap E B) := by
  refine ⟨fun i j ↦ hstar _ _, fun i j p q ↦ ?_, ?_, fun B ↦ ?_⟩
  · rw [hmul]
    by_cases hjp : j = p
    · subst hjp; simp only [↓reduceIte]
    · have hne : e j ≠ e p := fun h ↦ hjp (e.injective h)
      simp only [hjp, hne, ↓reduceIte]
  · rw [Equiv.sum_comp e (fun p ↦ E p p)]; exact hsum
  · rw [matrixUnitsMap_eq, matrixUnitsMap_eq]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.reindex_apply]

lemma coarsenMatrixUnitsLe_of_finProd {A : Type*} [AddCommMonoid A]
    {d d' : ℕ} (hd : d ≤ d') (hrm : 2 ^ d * 2 ^ (d' - d) = 2 ^ d')
    {E'_prod : Fin (2 ^ d * 2 ^ (d' - d)) → Fin (2 ^ d * 2 ^ (d' - d)) → A}
    {f : Fin (2 ^ d) → Fin (2 ^ d) → A}
    (halign : ∀ a b : Fin (2 ^ d),
      ∑ t : Fin (2 ^ (d' - d)), E'_prod (finProdFinEquiv (a, t)) (finProdFinEquiv (b, t)) =
        f a b) :
    coarsenMatrixUnitsLe hd
      (fun p q ↦ E'_prod ((finCongr hrm).symm p) ((finCongr hrm).symm q)) = f := by
  funext a b
  dsimp only [coarsenMatrixUnitsLe]
  rw [← halign a b]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

lemma matrixUnitsMap_sum {A : Type*} [NonUnitalCStarAlgebra A] {N : ℕ} {ι : Type*}
    (s : Finset ι) (E : Fin N → Fin N → A) (F : ι → Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E (∑ x ∈ s, F x) = ∑ x ∈ s, matrixUnitsMap E (F x) := by
  simp only [matrixUnitsMap_eq, Matrix.sum_apply, Finset.sum_smul]
  calc ∑ i : Fin N, ∑ j : Fin N, ∑ x ∈ s, F x i j • E i j
      = ∑ i : Fin N, ∑ x ∈ s, ∑ j : Fin N, F x i j • E i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x ∈ s, ∑ i : Fin N, ∑ j : Fin N, F x i j • E i j := Finset.sum_comm

end DyadicMatrixUnits

section DyadicBlockAssembly

/-- Assemble a `2 ^ d × 2 ^ d` unital matrix-unit system `E` from subdivided block projections
`qb l m` and remainder projections `q_rem t` linked to a common reference projection `p₀`,
together with exact matrices `B a` representing `S * A_el a`. -/
private lemma dyadic_matrixUnits_assembly
    {A : Type*} [CStarAlgebra A]
    {L : ℕ} {k : Fin L → ℕ} (hk : ∀ l, 0 < k l)
    {e : (l : Fin L) → Fin (k l) → Fin (k l) → A}
    (he_star : ∀ l r s, star (e l r s) = e l s r)
    (he_mul : ∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0)
    (he_orth : ∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0)
    {c_cnt : Fin L → ℕ} {R d : ℕ}
    (hcard : (∑ l : Fin L, c_cnt l * k l) + R = 2 ^ d)
    {ql : Fin L → A} {qb : (l : Fin L) → Fin (c_cnt l) → A}
    (hqb_p : ∀ l m, IsStarProjection (qb l m))
    (hqb_o : ∀ l m₁ m₂, m₁ ≠ m₂ → qb l m₁ * qb l m₂ = 0)
    (hqb_sum : ∀ l, ∑ m : Fin (c_cnt l), qb l m = ql l)
    (hqb_le_l : ∀ l m, qb l m * e l ⟨0, hk l⟩ ⟨0, hk l⟩ = qb l m)
    (hqb_le_r : ∀ l m, e l ⟨0, hk l⟩ ⟨0, hk l⟩ * qb l m = qb l m)
    {p₀ : A}
    {u : (l : Fin L) → Fin (c_cnt l) → A}
    (hu_star : ∀ l m, star (u l m) * u l m = p₀)
    (hu_mul : ∀ l m, u l m * star (u l m) = qb l m)
    (hu_left : ∀ l m, qb l m * u l m = u l m)
    (hu_right : ∀ l m, u l m * p₀ = u l m)
    {q_rem : Fin R → A}
    (hqr_p : ∀ t, IsStarProjection (q_rem t))
    (hqr_o : ∀ t₁ t₂, t₁ ≠ t₂ → q_rem t₁ * q_rem t₂ = 0)
    (hqr_sum : ∑ t : Fin R, q_rem t =
      1 - ∑ l : Fin L, ∑ r : Fin (k l), e l r ⟨0, hk l⟩ * ql l * e l ⟨0, hk l⟩ r)
    {u_rem : Fin R → A}
    (hur_star : ∀ t, star (u_rem t) * u_rem t = p₀)
    (hur_mul : ∀ t, u_rem t * star (u_rem t) = q_rem t)
    (hur_left : ∀ t, q_rem t * u_rem t = u_rem t)
    (hur_right : ∀ t, u_rem t * p₀ = u_rem t)
    {n : ℕ} (c : Fin n → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ) :
    ∃ (E : Fin (2 ^ d) → Fin (2 ^ d) → A)
      (B : Fin n → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ),
      (∀ i j, star (E i j) = E j i) ∧
      (∀ i j p q, E i j * E p q = if j = p then E i q else 0) ∧
      (∑ i : Fin (2 ^ d), E i i = 1) ∧
      (∀ a : Fin n, matrixUnitsMap E (B a) =
        (∑ l : Fin L, ∑ r : Fin (k l), e l r ⟨0, hk l⟩ * ql l * e l ⟨0, hk l⟩ r) *
          (∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c a l r s • e l r s)) := by
  let r₀ : (l : Fin L) → Fin (k l) := fun l ↦ ⟨0, hk l⟩
  let blkProj : (l : Fin L) → Fin (c_cnt l) → Fin (k l) → A :=
    fun l m r ↦ e l r (r₀ l) * qb l m * e l (r₀ l) r
  have hblk_p : ∀ l m r, IsStarProjection (blkProj l m r) := fun l m r ↦ by
    refine ⟨?_, ?_⟩
    · change blkProj l m r * blkProj l m r = blkProj l m r
      dsimp only [blkProj]
      calc e l r (r₀ l) * qb l m * e l (r₀ l) r * (e l r (r₀ l) * qb l m * e l (r₀ l) r)
          = e l r (r₀ l) * qb l m * (e l (r₀ l) r * e l r (r₀ l)) * qb l m * e l (r₀ l) r := by
            simp only [mul_assoc]
        _ = e l r (r₀ l) * (qb l m * e l (r₀ l) (r₀ l)) * qb l m * e l (r₀ l) r := by
            rw [he_mul]; simp only [↓reduceIte, mul_assoc]
        _ = e l r (r₀ l) * (qb l m * qb l m) * e l (r₀ l) r := by
            rw [hqb_le_l l m]; simp only [mul_assoc]
        _ = e l r (r₀ l) * qb l m * e l (r₀ l) r := by rw [(hqb_p l m).isIdempotentElem.eq]
    · change star (blkProj l m r) = blkProj l m r
      dsimp only [blkProj]
      rw [star_mul, star_mul, he_star, he_star, (hqb_p l m).isSelfAdjoint.star_eq, mul_assoc]
  let σ_blk := Σ l : Fin L, Fin (c_cnt l) × Fin (k l)
  let blkFun : σ_blk → A := fun x ↦ blkProj x.1 x.2.1 x.2.2
  have hblk_orth : ∀ x y : σ_blk, x ≠ y → blkFun x * blkFun y = 0 := by
    rintro ⟨l₁, m₁, r₁⟩ ⟨l₂, m₂, r₂⟩ hne
    dsimp only [blkFun, blkProj]
    by_cases hl : l₁ = l₂
    · subst hl
      by_cases hr : r₁ = r₂
      · subst hr
        have hm : m₁ ≠ m₂ := fun hm ↦ hne (by rw [hm])
        calc e l₁ r₁ (r₀ l₁) * qb l₁ m₁ * e l₁ (r₀ l₁) r₁ *
              (e l₁ r₁ (r₀ l₁) * qb l₁ m₂ * e l₁ (r₀ l₁) r₁)
            = e l₁ r₁ (r₀ l₁) * qb l₁ m₁ * (e l₁ (r₀ l₁) r₁ * e l₁ r₁ (r₀ l₁)) *
                qb l₁ m₂ * e l₁ (r₀ l₁) r₁ := by simp only [mul_assoc]
          _ = e l₁ r₁ (r₀ l₁) * ((qb l₁ m₁ * e l₁ (r₀ l₁) (r₀ l₁)) * qb l₁ m₂) *
                e l₁ (r₀ l₁) r₁ := by rw [he_mul]; simp only [↓reduceIte, mul_assoc]
          _ = 0 := by
              rw [hqb_le_l l₁ m₁, hqb_o l₁ m₁ m₂ hm, mul_zero, zero_mul]
      · calc e l₁ r₁ (r₀ l₁) * qb l₁ m₁ * e l₁ (r₀ l₁) r₁ *
              (e l₁ r₂ (r₀ l₁) * qb l₁ m₂ * e l₁ (r₀ l₁) r₂)
            = e l₁ r₁ (r₀ l₁) * qb l₁ m₁ * (e l₁ (r₀ l₁) r₁ * e l₁ r₂ (r₀ l₁)) *
                (qb l₁ m₂ * e l₁ (r₀ l₁) r₂) := by simp only [mul_assoc]
          _ = 0 := by rw [he_mul]; simp [hr]
    · calc e l₁ r₁ (r₀ l₁) * qb l₁ m₁ * e l₁ (r₀ l₁) r₁ *
            (e l₂ r₂ (r₀ l₂) * qb l₂ m₂ * e l₂ (r₀ l₂) r₂)
          = e l₁ r₁ (r₀ l₁) * qb l₁ m₁ * (e l₁ (r₀ l₁) r₁ * e l₂ r₂ (r₀ l₂)) *
              (qb l₂ m₂ * e l₂ (r₀ l₂) r₂) := by simp only [mul_assoc]
        _ = 0 := by rw [he_orth l₁ l₂ hl, mul_zero, zero_mul]
  let S : A := ∑ x : σ_blk, blkFun x
  have hS_eq : S = ∑ l : Fin L, ∑ r : Fin (k l), e l r (r₀ l) * ql l * e l (r₀ l) r := by
    dsimp only [S, blkFun, blkProj]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, hqb_sum l]
  have hblk_mul_S : ∀ x : σ_blk, blkFun x * S = blkFun x := fun x ↦ by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · exact (hblk_p x.1 x.2.1 x.2.2).isIdempotentElem.eq
    · intro y _ hy; exact hblk_orth x y hy.symm
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hS_idem : S * S = S := by
    conv_lhs => rw [show S = ∑ x : σ_blk, blkFun x from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ hblk_mul_S x
  let S_rem : A := 1 - S
  have hS_rem_orth : S * S_rem = 0 := by
    dsimp only [S_rem]; rw [mul_sub, mul_one, hS_idem, sub_self]
  have hqr_sum' : ∑ t : Fin R, q_rem t = S_rem := hqr_sum.trans (by rw [← hS_eq])
  have hS_rem_mul_q : ∀ s : Fin R, S_rem * q_rem s = q_rem s := fun s ↦ by
    rw [← hqr_sum', Finset.sum_mul, Finset.sum_eq_single s]
    · exact (hqr_p s).isIdempotentElem.eq
    · intro t _ ht; exact hqr_o t s ht
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hblk_q_orth : ∀ (x : σ_blk) (s : Fin R), blkFun x * q_rem s = 0 := fun x s ↦ by
    calc blkFun x * q_rem s = (blkFun x * S) * (S_rem * q_rem s) := by
          rw [hblk_mul_S x, hS_rem_mul_q s]
      _ = blkFun x * (S * S_rem) * q_rem s := by simp only [mul_assoc]
      _ = 0 := by rw [hS_rem_orth, mul_zero, zero_mul]
  let ι := σ_blk ⊕ Fin R
  have hcard_ι : Fintype.card ι = 2 ^ d := by
    simpa [ι, σ_blk] using hcard
  let eqv : Fin (2 ^ d) ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
  let w_ι : ι → A := fun z ↦ match z with
    | Sum.inl x => e x.1 x.2.2 (r₀ x.1) * u x.1 x.2.1
    | Sum.inr t => u_rem t
  let supp_ι : ι → A := fun z ↦ match z with
    | Sum.inl x => blkFun x
    | Sum.inr t => q_rem t
  have hw_right : ∀ z : ι, w_ι z * p₀ = w_ι z := fun z ↦ by
    rcases z with ⟨l, m, r⟩ | t
    · dsimp only [w_ι]; rw [mul_assoc, hu_right l m]
    · exact hur_right t
  have hw_mul : ∀ z : ι, w_ι z * star (w_ι z) = supp_ι z := fun z ↦ by
    rcases z with ⟨l, m, r⟩ | t
    · dsimp only [w_ι, supp_ι, blkFun, blkProj]
      rw [star_mul, he_star]
      calc e l r (r₀ l) * u l m * (star (u l m) * e l (r₀ l) r)
          = e l r (r₀ l) * (u l m * star (u l m)) * e l (r₀ l) r := by simp only [mul_assoc]
        _ = e l r (r₀ l) * qb l m * e l (r₀ l) r := by rw [hu_mul l m]
    · exact hur_mul t
  have hw_left : ∀ z : ι, supp_ι z * w_ι z = w_ι z := fun z ↦ by
    rcases z with ⟨l, m, r⟩ | t
    · dsimp only [w_ι, supp_ι, blkFun, blkProj]
      calc e l r (r₀ l) * qb l m * e l (r₀ l) r * (e l r (r₀ l) * u l m)
          = e l r (r₀ l) * qb l m * (e l (r₀ l) r * e l r (r₀ l)) * u l m := by
            simp only [mul_assoc]
        _ = e l r (r₀ l) * (qb l m * e l (r₀ l) (r₀ l)) * u l m := by
            rw [he_mul]; simp only [↓reduceIte, mul_assoc]
        _ = e l r (r₀ l) * (qb l m * u l m) := by rw [hqb_le_l l m, mul_assoc]
        _ = e l r (r₀ l) * u l m := by rw [hu_left l m]
    · exact hur_left t
  have hsupp_sa : ∀ z : ι, star (supp_ι z) = supp_ι z := fun z ↦ by
    rcases z with ⟨l, m, r⟩ | t
    · exact (hblk_p l m r).isSelfAdjoint.star_eq
    · exact (hqr_p t).isSelfAdjoint.star_eq
  have hsupp_orth : ∀ x y : ι, x ≠ y → supp_ι x * supp_ι y = 0 := by
    intro x y hxy
    rcases x with x | t <;> rcases y with y | s
    · exact hblk_orth x y (fun h ↦ hxy (by rw [h]))
    · exact hblk_q_orth x s
    · have h0 := congrArg star (hblk_q_orth y t)
      rw [star_mul, star_zero, (hblk_p y.1 y.2.1 y.2.2).isSelfAdjoint.star_eq,
        (hqr_p t).isSelfAdjoint.star_eq] at h0
      exact h0
    · exact hqr_o t s (fun h ↦ hxy (by rw [h]))
  have hw_star_mul : ∀ x y : ι, star (w_ι x) * w_ι y = if x = y then p₀ else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rcases x with ⟨l, m, r⟩ | t
      · dsimp only [w_ι]
        rw [star_mul, he_star]
        calc star (u l m) * e l (r₀ l) r * (e l r (r₀ l) * u l m)
            = star (u l m) * (e l (r₀ l) r * e l r (r₀ l)) * u l m := by simp only [mul_assoc]
          _ = star (u l m) * (e l (r₀ l) (r₀ l) * (qb l m * u l m)) := by
              rw [he_mul]; simp only [↓reduceIte, hu_left l m, mul_assoc]
          _ = star (u l m) * u l m := by
              rw [← mul_assoc (e l (r₀ l) (r₀ l)), hqb_le_r l m, hu_left l m]
          _ = p₀ := hu_star l m
      · exact hur_star t
    · simp only [hxy, ↓reduceIte]
      have h1 : star (w_ι x) = star (w_ι x) * supp_ι x := by
        simpa [star_mul, hsupp_sa x] using congrArg star (hw_left x).symm
      calc star (w_ι x) * w_ι y
          = (star (w_ι x) * supp_ι x) * (supp_ι y * w_ι y) := by rw [← h1, hw_left y]
        _ = star (w_ι x) * (supp_ι x * supp_ι y) * w_ι y := by simp only [mul_assoc]
        _ = 0 := by rw [hsupp_orth x y hxy, mul_zero, zero_mul]
  let E : Fin (2 ^ d) → Fin (2 ^ d) → A := fun i j ↦ w_ι (eqv i) * star (w_ι (eqv j))
  have hE_star : ∀ i j, star (E i j) = E j i := fun i j ↦ by
    dsimp only [E]; rw [star_mul, star_star]
  have hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0 := fun i j p q ↦ by
    dsimp only [E]
    calc w_ι (eqv i) * star (w_ι (eqv j)) * (w_ι (eqv p) * star (w_ι (eqv q)))
        = w_ι (eqv i) * (star (w_ι (eqv j)) * w_ι (eqv p)) * star (w_ι (eqv q)) := by
          simp only [mul_assoc]
      _ = w_ι (eqv i) * (if eqv j = eqv p then p₀ else 0) * star (w_ι (eqv q)) := by
          rw [hw_star_mul]
      _ = if j = p then w_ι (eqv i) * star (w_ι (eqv q)) else 0 := by
          by_cases hjp : j = p
          · subst hjp; simp only [↓reduceIte, hw_right]
          · have hne : eqv j ≠ eqv p := fun h ↦ hjp (eqv.injective h)
            simp [hjp, hne]
  have hE_sum : ∑ i : Fin (2 ^ d), E i i = 1 := by
    dsimp only [E]
    rw [Equiv.sum_comp eqv (fun z ↦ w_ι z * star (w_ι z))]
    simp_rw [hw_mul]
    dsimp only [ι]
    rw [Fintype.sum_sum_type]
    dsimp only [supp_ι]
    rw [hqr_sum']
    change S + S_rem = 1; dsimp only [S_rem]; abel
  let B : Fin n → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ := fun a ↦
    ∑ l : Fin L, ∑ m : Fin (c_cnt l), ∑ r : Fin (k l), ∑ s : Fin (k l),
      c a l r s • Matrix.single (eqv.symm (Sum.inl ⟨l, m, r⟩))
        (eqv.symm (Sum.inl ⟨l, m, s⟩)) 1
  have hS_e : ∀ (l : Fin L) (r s : Fin (k l)),
      S * e l r s = e l r (r₀ l) * ql l * e l (r₀ l) s := fun l r s ↦ by
    rw [hS_eq, Finset.sum_mul, Finset.sum_eq_single l]
    · rw [Finset.sum_mul, Finset.sum_eq_single r]
      · rw [mul_assoc (e l r (r₀ l) * ql l), he_mul]; simp only [↓reduceIte]
      · intro r' _ hr'
        rw [mul_assoc (e l r' (r₀ l) * ql l), he_mul]; simp [hr']
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro l' _ hl'
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      rw [mul_assoc (e l' r' (r₀ l') * ql l'), he_orth l' l hl', mul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  refine ⟨E, B, hE_star, hE_mul, hE_sum, fun a ↦ ?_⟩
  rw [← hS_eq]
  dsimp only [B]
  rw [Finset.mul_sum, matrixUnitsMap_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, matrixUnitsMap_sum]
  have hinner : ∀ m : Fin (c_cnt l),
      matrixUnitsMap E (∑ r : Fin (k l), ∑ s : Fin (k l),
        c a l r s • Matrix.single (eqv.symm (Sum.inl ⟨l, m, r⟩))
          (eqv.symm (Sum.inl ⟨l, m, s⟩)) 1) =
      ∑ r : Fin (k l), ∑ s : Fin (k l),
        c a l r s • (e l r (r₀ l) * qb l m * e l (r₀ l) s) := fun m ↦ by
    rw [matrixUnitsMap_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [matrixUnitsMap_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [matrixUnitsMap_smul, matrixUnitsMap_single, one_smul]
    congr 1
    dsimp only [E]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only [w_ι]
    rw [star_mul, he_star]
    calc e l r (r₀ l) * u l m * (star (u l m) * e l (r₀ l) s)
        = e l r (r₀ l) * (u l m * star (u l m)) * e l (r₀ l) s := by simp only [mul_assoc]
      _ = e l r (r₀ l) * qb l m * e l (r₀ l) s := by rw [hu_mul l m]
  simp_rw [hinner]
  have hswap : ∑ m : Fin (c_cnt l), ∑ r : Fin (k l), ∑ s : Fin (k l),
        c a l r s • (e l r (r₀ l) * qb l m * e l (r₀ l) s) =
      ∑ r : Fin (k l), ∑ s : Fin (k l),
        c a l r s • (e l r (r₀ l) * ql l * e l (r₀ l) s) := by
    calc ∑ m : Fin (c_cnt l), ∑ r : Fin (k l), ∑ s : Fin (k l),
            c a l r s • (e l r (r₀ l) * qb l m * e l (r₀ l) s)
        = ∑ r : Fin (k l), ∑ m : Fin (c_cnt l), ∑ s : Fin (k l),
            c a l r s • (e l r (r₀ l) * qb l m * e l (r₀ l) s) := Finset.sum_comm
      _ = ∑ r : Fin (k l), ∑ s : Fin (k l), ∑ m : Fin (c_cnt l),
            c a l r s • (e l r (r₀ l) * qb l m * e l (r₀ l) s) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin (k l), ∑ s : Fin (k l),
            c a l r s • (e l r (r₀ l) * ql l * e l (r₀ l) s) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hqb_sum l]
  rw [hswap]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_smul_comm, hS_e l r s]

/-- Abstract conjugation perturbation bound in GNS norm. -/
private lemma norm_sub_conj_lt
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (ι : A →L[ℂ] K)
    (hstar : ∀ a : A, ‖ι (star a)‖ = ‖ι a‖)
    (hml : ∀ a b : A, ‖ι (a * b)‖ ≤ ‖a‖ * ‖ι b‖)
    (hmr : ∀ a b : A, ‖ι (a * b)‖ ≤ ‖ι a‖ * ‖b‖)
    {y b w : A} {η M_y ε_w : ℝ} (hη : 0 < η) (hMy : 0 < M_y) (hεw : ε_w = η / (4 * M_y))
    (hy_lt : ‖y‖ < M_y) (hb_norm : ‖b‖ ≤ ‖y‖) (hw_norm : ‖w‖ ≤ 1)
    (hb_ap : ‖ι (y - b)‖ < η / 2) (hw_ap : ‖ι (w - 1)‖ < ε_w) :
    ‖ι (y - star w * b * w)‖ < η := by
  have hεw_pos : 0 < ε_w := by rw [hεw]; exact div_pos hη (by positivity)
  have hconj_err : ‖ι (b - star w * b * w)‖ < η / 2 := by
    have hsplit : b - star w * b * w = -(star (w - 1) * (b * w) + b * (w - 1)) := by
      rw [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel
    rw [hsplit, map_neg, norm_neg, map_add]
    have ht1 : ‖ι (star (w - 1) * (b * w))‖ ≤ ‖ι (w - 1)‖ * ‖y‖ := by
      calc ‖ι (star (w - 1) * (b * w))‖
          ≤ ‖ι (star (w - 1))‖ * ‖b * w‖ := hmr _ _
        _ = ‖ι (w - 1)‖ * ‖b * w‖ := by rw [hstar]
        _ ≤ ‖ι (w - 1)‖ * (‖b‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖ι (w - 1)‖ * (‖y‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hb_norm hw_norm (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖ι (w - 1)‖ * ‖y‖ := by rw [mul_one]
    have ht2 : ‖ι (b * (w - 1))‖ ≤ ‖y‖ * ‖ι (w - 1)‖ := by
      calc ‖ι (b * (w - 1))‖
          ≤ ‖b‖ * ‖ι (w - 1)‖ := hml _ _
        _ ≤ ‖y‖ * ‖ι (w - 1)‖ := mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _)
    have hsum_le : ‖ι (star (w - 1) * (b * w)) + ι (b * (w - 1))‖ ≤
        2 * ‖y‖ * ‖ι (w - 1)‖ := by
      have htri := norm_add_le (ι (star (w - 1) * (b * w))) (ι (b * (w - 1)))
      linarith
    have hlt2 : 2 * ‖y‖ * ‖ι (w - 1)‖ < 2 * M_y * ε_w := by
      calc 2 * ‖y‖ * ‖ι (w - 1)‖
          ≤ 2 * ‖y‖ * ε_w := mul_le_mul_of_nonneg_left hw_ap.le (by positivity)
        _ < 2 * M_y * ε_w := by nlinarith
    have heq2 : 2 * M_y * ε_w = η / 2 := by rw [hεw]; field_simp; ring
    linarith
  have hsplit_tot : y - star w * b * w = (y - b) + (b - star w * b * w) := by abel
  rw [hsplit_tot, map_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

end DyadicBlockAssembly

section DyadicApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Dyadic matrix-unit approximation**: in an injective concrete Type $\mathrm{II}_1$ factor
$(M, D)$ with unique tracial state $\tau$, any finite subset $x_0, \dots, x_{n-1} \in M$ can be
approximated within $\varepsilon$ in $\|\cdot\|_2$ by elements of a single unital dyadic matrix
subalgebra $M_{2^d}(\mathbb{C}) \subseteq M$ of arbitrarily large order $d \ge d_0$. -/
theorem exists_dyadic_matrixUnits_approx {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {n : ℕ} (x : Fin n → M) (d₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (E : Fin (2 ^ d) → Fin (2 ^ d) → M)
      (B : Fin n → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ),
      d₀ ≤ d ∧
      (∀ i j, star (E i j) = E j i) ∧
      (∀ i j p q, E i j * E p q = if j = p then E i q else 0) ∧
      (∑ i : Fin (2 ^ d), E i i = 1) ∧
      (∀ a : Fin n, ‖τ.toGNS (x a - matrixUnitsMap E (B a))‖ < ε) := by
  have hD := hT.2.2.1
  obtain ⟨L, k, e, c, hk, he_star, he_mul, he_orth, he_sum, hdiag_pos, herr⟩ :=
    exists_finDim_matrixSum_approx hM hT hτ hτ_proj x (half_pos hε)
  let A_el : Fin n → M := fun a ↦
    ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c a l r s • e l r s
  set M_norm : ℝ := 1 + ∑ a : Fin n, ‖A_el a‖
  have hM_pos : 0 < M_norm := by
    have hnn : 0 ≤ ∑ a : Fin n, ‖A_el a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [M_norm]; linarith
  have hA_lt_M : ∀ a : Fin n, ‖A_el a‖ < M_norm := fun a ↦ by
    have hle : ‖A_el a‖ ≤ ∑ a' : Fin n, ‖A_el a'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    dsimp only [M_norm]; linarith
  let K_tot : ℕ := ∑ l : Fin L, k l
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((K_tot : ℝ) / (ε / (2 * M_norm)) ^ 2)
  let d : ℕ := max d₀ N_big
  have hd_ge : d₀ ≤ d := le_max_left d₀ N_big
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hK_div : (K_tot : ℝ) / (2 ^ d : ℝ) < (ε / (2 * M_norm)) ^ 2 := by
    have hlt1 : (N_big : ℝ) < (2 ^ d : ℝ) := by
      have h1 : N_big ≤ d := le_max_right d₀ N_big
      have h2 : d < 2 ^ d := Nat.lt_two_pow_self
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hpos_rhs : 0 < (ε / (2 * M_norm)) ^ 2 := sq_pos_of_pos (div_pos hε (by positivity))
    rw [div_lt_iff₀ h2d_pos]
    have h2 : (K_tot : ℝ) < (ε / (2 * M_norm)) ^ 2 * (N_big : ℝ) := by
      rwa [div_lt_iff₀ hpos_rhs, mul_comm] at hN_big
    nlinarith
  let r₀ : (l : Fin L) → Fin (k l) := fun l ↦ ⟨0, hk l⟩
  let p_base : Fin L → M := fun l ↦ e l (r₀ l) (r₀ l)
  have hp_base : ∀ l, IsStarProjection (p_base l) := fun l ↦
    ⟨by dsimp only [IsIdempotentElem, p_base]; rw [he_mul]; simp only [↓reduceIte], he_star l _ _⟩
  have hτ_same : ∀ (l : Fin L) (r : Fin (k l)), τ (e l r r) = τ (p_base l) := fun l r ↦ by
    calc τ (e l r r) = τ (e l r (r₀ l) * e l (r₀ l) r) := by rw [he_mul]; simp only [↓reduceIte]
      _ = τ (e l (r₀ l) r * e l r (r₀ l)) := hτ.map_mul_comm _ _
      _ = τ (p_base l) := by dsimp only [p_base]; rw [he_mul]; simp only [↓reduceIte]
  have hsum_τ : ∑ l : Fin L, (k l : ℝ) * (τ (p_base l)).re = 1 := by
    have h1 := congrArg (fun z : M ↦ (τ z).re) he_sum
    rw [hτ.map_one, Complex.one_re, map_sum, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum, Complex.re_sum]
    simp_rw [hτ_same l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let c_cnt : Fin L → ℕ := fun l ↦ ⌊(2 ^ d : ℝ) * (τ (p_base l)).re⌋₊
  have hc_le_real : ∀ l, (c_cnt l : ℝ) ≤ (2 ^ d : ℝ) * (τ (p_base l)).re := fun l ↦
    Nat.floor_le (mul_nonneg h2d_pos.le (hdiag_pos l (r₀ l)).le)
  have hc_lt_real : ∀ l, (2 ^ d : ℝ) * (τ (p_base l)).re < (c_cnt l : ℝ) + 1 := fun l ↦
    Nat.lt_floor_add_one _
  have hsum_ck_le : ∑ l : Fin L, c_cnt l * k l ≤ 2 ^ d := by
    have hR : ((∑ l : Fin L, c_cnt l * k l : ℕ) : ℝ) ≤ (2 ^ d : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ l : Fin L, ((c_cnt l * k l : ℕ) : ℝ)
          = ∑ l : Fin L, (c_cnt l : ℝ) * (k l : ℝ) := by simp [Nat.cast_mul]
        _ ≤ ∑ l : Fin L, ((2 ^ d : ℝ) * (τ (p_base l)).re) * (k l : ℝ) :=
            Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_right (hc_le_real l) (Nat.cast_nonneg _)
        _ = (2 ^ d : ℝ) * ∑ l : Fin L, (k l : ℝ) * (τ (p_base l)).re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (2 ^ d : ℝ) := by rw [hsum_τ, mul_one]
    exact_mod_cast hR
  let R : ℕ := 2 ^ d - ∑ l : Fin L, c_cnt l * k l
  have hR_le_K : R ≤ K_tot := by
    have hR_real : (R : ℝ) ≤ (K_tot : ℝ) := by
      have hcast : (R : ℝ) = (2 ^ d : ℝ) - ∑ l : Fin L, (c_cnt l : ℝ) * (k l : ℝ) := by
        dsimp only [R]
        rw [Nat.cast_sub hsum_ck_le, Nat.cast_sum]
        simp [Nat.cast_mul]
      rw [hcast]
      have h1 : (2 ^ d : ℝ) = ∑ l : Fin L, ((2 ^ d : ℝ) * (τ (p_base l)).re) * (k l : ℝ) := by
        calc (2 ^ d : ℝ) = (2 ^ d : ℝ) * ∑ l : Fin L, (k l : ℝ) * (τ (p_base l)).re := by
              rw [hsum_τ, mul_one]
          _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [h1, ← Finset.sum_sub_distrib]
      dsimp only [K_tot]; rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have h2 := hc_lt_real l
      have hkl : (0 : ℝ) ≤ (k l : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast hR_real
  let δ : ℝ≥0∞ := ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹
  have h2d_ne0 : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h2d_netop : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hδ_ne_top : δ ≠ ⊤ := ENNReal.inv_ne_top.mpr h2d_ne0
  have h2d_mul_δ : ((2 ^ d : ℕ) : ℝ≥0∞) * δ = 1 := ENNReal.mul_inv_cancel h2d_ne0 h2d_netop
  have hδ_toReal : δ.toReal = (2 ^ d : ℝ)⁻¹ := by
    dsimp only [δ]; rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hDp_base_ne : ∀ l, D (p_base l) ≠ ⊤ := fun l ↦ by
    have hm : D (p_base l) ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨p_base l, hp_base l, rfl⟩
    rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
    exact (hm.trans_lt ENNReal.one_lt_top).ne
  have hDp_base_toReal : ∀ l, (D (p_base l)).toReal = (τ (p_base l)).re := fun l ↦ by
    have h1 := congrArg Complex.re (hτ_proj (p_base l) (hp_base l)); simpa using h1.symm
  have hcδ_le : ∀ l, (c_cnt l : ℝ≥0∞) * δ ≤ D (p_base l) := fun l ↦ by
    have h1 : (c_cnt l : ℝ) * (2 ^ d : ℝ)⁻¹ ≤ (D (p_base l)).toReal := by
      rw [hDp_base_toReal l, mul_inv_le_iff₀ h2d_pos, mul_comm]
      exact hc_le_real l
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδ_ne_top),
      ← ENNReal.ofReal_toReal (hDp_base_ne l)]
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, hδ_toReal]
  choose ql hql_p hql_le hDql using fun l : Fin L ↦
    exists_projLe_with_dimension hT (hp_base l) (hcδ_le l)
  choose qb hqb_p hqb_o hqb_D hqb_sum using fun l : Fin L ↦
    exists_equal_partition_of_proj hT (c_cnt l) (hql_p l) (hDql l)
  have hδ_le1 : δ ≤ D (1 : M) := by
    rw [hT.apply_one_eq_one, ← h2d_mul_δ]
    have h1 : (1 : ℝ≥0∞) ≤ ((2 ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.one_le_two_pow
    simpa using mul_le_mul_left h1 δ
  obtain ⟨p₀, hp₀, _, hDp₀⟩ := exists_projLe_with_dimension hT isStarProjection_one_mem hδ_le1
  choose u hu_star hu_mul hu_left hu_right using fun (l : Fin L) (m : Fin (c_cnt l)) ↦
    exists_partialIsometry_of_dimension_eq hT hp₀ (hqb_p l m) (hDp₀.trans (hqb_D l m).symm)
  have hqb_le_base : ∀ l m, StarProjection.ProjLe (qb l m) (p_base l) := fun l m ↦ by
    have h1 : StarProjection.ProjLe (qb l m) (ql l) := by
      rw [← hqb_sum l]
      exact projLe_finset_sum (fun i _ ↦ hqb_p l i) (fun i _ j _ hij ↦ hqb_o l i j hij)
        (Finset.mem_univ m)
    rw [StarProjection.projLe_iff]
    calc qb l m * p_base l = (qb l m * ql l) * p_base l := by rw [h1.mul_eq]
      _ = qb l m * (ql l * p_base l) := mul_assoc _ _ _
      _ = qb l m * ql l := by rw [(hql_le l).mul_eq]
      _ = qb l m := h1.mul_eq
  let P_lr : (l : Fin L) → Fin (k l) → M := fun l r ↦ e l r (r₀ l) * ql l * e l (r₀ l) r
  have hP_lr_p : ∀ l r, IsStarProjection (P_lr l r) := fun l r ↦ by
    refine ⟨?_, ?_⟩
    · change P_lr l r * P_lr l r = P_lr l r
      dsimp only [P_lr]
      calc e l r (r₀ l) * ql l * e l (r₀ l) r * (e l r (r₀ l) * ql l * e l (r₀ l) r)
          = e l r (r₀ l) * ql l * (e l (r₀ l) r * e l r (r₀ l)) * ql l * e l (r₀ l) r := by
            simp only [mul_assoc]
        _ = e l r (r₀ l) * (ql l * p_base l) * ql l * e l (r₀ l) r := by
            rw [he_mul]; simp only [↓reduceIte, p_base, mul_assoc]
        _ = e l r (r₀ l) * (ql l * ql l) * e l (r₀ l) r := by
            rw [(hql_le l).mul_eq]; simp only [mul_assoc]
        _ = e l r (r₀ l) * ql l * e l (r₀ l) r := by rw [(hql_p l).isIdempotentElem.eq]
    · change star (P_lr l r) = P_lr l r
      dsimp only [P_lr]
      rw [star_mul, star_mul, he_star, he_star, (hql_p l).isSelfAdjoint.star_eq, mul_assoc]
  have hP_lr_D : ∀ l r, D (P_lr l r) = (c_cnt l : ℝ≥0∞) * δ := fun l r ↦ by
    have heqv : StarProjection.MurrayVonNeumannEquiv (ql l) (P_lr l r) := by
      refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨e l r (r₀ l) * ql l, ?_, ?_⟩
      · rw [star_mul, he_star, (hql_p l).isSelfAdjoint.star_eq]
        calc ql l * e l (r₀ l) r * (e l r (r₀ l) * ql l)
            = ql l * (e l (r₀ l) r * e l r (r₀ l)) * ql l := by simp only [mul_assoc]
          _ = (ql l * p_base l) * ql l := by rw [he_mul]; simp only [↓reduceIte, p_base]
          _ = ql l := by rw [(hql_le l).mul_eq, (hql_p l).isIdempotentElem.eq]
      · rw [star_mul, he_star, (hql_p l).isSelfAdjoint.star_eq]
        calc e l r (r₀ l) * ql l * (ql l * e l (r₀ l) r)
            = e l r (r₀ l) * (ql l * ql l) * e l (r₀ l) r := by simp only [mul_assoc]
          _ = P_lr l r := by rw [(hql_p l).isIdempotentElem.eq]
    exact (hD.congr_of_murrayVonNeumannEquiv (hql_p l) (hP_lr_p l r) heqv).symm.trans (hDql l)
  let σ_lr := Σ l : Fin L, Fin (k l)
  let PFun : σ_lr → M := fun x ↦ P_lr x.1 x.2
  have hP_orth : ∀ x y : σ_lr, x ≠ y → PFun x * PFun y = 0 := by
    rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ hne
    dsimp only [PFun, P_lr]
    by_cases hl : l₁ = l₂
    · subst hl
      have hr : r₁ ≠ r₂ := fun hr ↦ hne (by rw [hr])
      calc e l₁ r₁ (r₀ l₁) * ql l₁ * e l₁ (r₀ l₁) r₁ *
            (e l₁ r₂ (r₀ l₁) * ql l₁ * e l₁ (r₀ l₁) r₂)
          = e l₁ r₁ (r₀ l₁) * ql l₁ * (e l₁ (r₀ l₁) r₁ * e l₁ r₂ (r₀ l₁)) *
              (ql l₁ * e l₁ (r₀ l₁) r₂) := by simp only [mul_assoc]
        _ = 0 := by rw [he_mul]; simp [hr]
    · calc e l₁ r₁ (r₀ l₁) * ql l₁ * e l₁ (r₀ l₁) r₁ *
            (e l₂ r₂ (r₀ l₂) * ql l₂ * e l₂ (r₀ l₂) r₂)
          = e l₁ r₁ (r₀ l₁) * ql l₁ * (e l₁ (r₀ l₁) r₁ * e l₂ r₂ (r₀ l₂)) *
              (ql l₂ * e l₂ (r₀ l₂) r₂) := by simp only [mul_assoc]
        _ = 0 := by rw [he_orth l₁ l₂ hl, mul_zero, zero_mul]
  let S : M := ∑ l : Fin L, ∑ r : Fin (k l), P_lr l r
  have hS_sigma : S = ∑ x : σ_lr, PFun x := (Fintype.sum_sigma (fun x : σ_lr ↦ P_lr x.1 x.2)).symm
  have hSp : IsStarProjection S := by
    rw [hS_sigma]
    exact isStarProjection_finset_sum Finset.univ PFun (fun x _ ↦ hP_lr_p x.1 x.2)
      (fun x _ y _ hxy ↦ hP_orth x y hxy)
  have hDS : D S = ((∑ l : Fin L, c_cnt l * k l : ℕ) : ℝ≥0∞) * δ := by
    rw [hS_sigma, dimension_finset_sum hD Finset.univ PFun (fun x _ ↦ hP_lr_p x.1 x.2)
      (fun x _ y _ hxy ↦ hP_orth x y hxy)]
    dsimp only [PFun]
    rw [Fintype.sum_sigma]
    simp_rw [hP_lr_D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_mul, ← mul_assoc, mul_comm (k l : ℝ≥0∞)]
  let S_rem : M := 1 - S
  have hS_rem_p : IsStarProjection S_rem :=
    projLe_isStarProjection_sub isStarProjection_one_mem hSp (StarProjection.projLe_one_right S)
  have hS_rem_orth : S * S_rem = 0 := by
    dsimp only [S_rem]; rw [mul_sub, mul_one, hSp.isIdempotentElem.eq, sub_self]
  have hDS_rem : D S_rem = (R : ℝ≥0∞) * δ := by
    have hadd := hD.map_add_of_mul_eq_zero hSp hS_rem_p hS_rem_orth
    rw [show S + S_rem = 1 by dsimp only [S_rem]; abel, hT.apply_one_eq_one, hDS] at hadd
    have hsplit : (1 : ℝ≥0∞) = ((∑ l : Fin L, c_cnt l * k l : ℕ) : ℝ≥0∞) * δ + (R : ℝ≥0∞) * δ := by
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hsum_ck_le, h2d_mul_δ]
    have hne : ((∑ l : Fin L, c_cnt l * k l : ℕ) : ℝ≥0∞) * δ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδ_ne_top
    exact (ENNReal.add_right_inj hne).mp (hadd.symm.trans hsplit)
  obtain ⟨q_rem, hqr_p, hqr_o, hqr_D, hqr_sum⟩ :=
    exists_equal_partition_of_proj hT R hS_rem_p hDS_rem
  choose u_rem hur_star hur_mul hur_left hur_right using fun t : Fin R ↦
    exists_partialIsometry_of_dimension_eq hT hp₀ (hqr_p t) (hDp₀.trans (hqr_D t).symm)
  obtain ⟨E, B, hE_star, hE_mul, hE_sum, hB_eq⟩ :=
    dyadic_matrixUnits_assembly hk he_star he_mul he_orth (Nat.add_sub_of_le hsum_ck_le)
      hqb_p hqb_o hqb_sum
      (fun l m ↦ (hqb_le_base l m).mul_eq)
      (fun l m ↦ (hqb_le_base l m).mul_eq_right (hqb_p l m) (hp_base l))
      hu_star hu_mul hu_left hu_right hqr_p hqr_o hqr_sum hur_star hur_mul hur_left hur_right c
  have hS_rem_norm : ‖τ.toGNS S_rem‖ < ε / (2 * M_norm) := by
    have hsq : ‖τ.toGNS S_rem‖ ^ 2 < (ε / (2 * M_norm)) ^ 2 := by
      rw [norm_toGNS_proj_sq τ hS_rem_p, hτ_proj S_rem hS_rem_p, Complex.ofReal_re, hDS_rem,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, hδ_toReal, ← div_eq_mul_inv]
      have hle : (R : ℝ) / (2 ^ d : ℝ) ≤ (K_tot : ℝ) / (2 ^ d : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hR_le_K) h2d_pos.le
      exact hle.trans_lt hK_div
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  refine ⟨d, E, B, hd_ge, hE_star, hE_mul, hE_sum, fun a ↦ ?_⟩
  rw [hB_eq a]
  change ‖τ.toGNS (x a - S * A_el a)‖ < ε
  have hsplit : x a - S * A_el a = (x a - A_el a) + S_rem * A_el a := by
    dsimp only [S_rem]; rw [sub_mul, one_mul]; abel
  rw [hsplit, map_add]
  have h2 : ‖τ.toGNS (S_rem * A_el a)‖ < ε / 2 := by
    calc ‖τ.toGNS (S_rem * A_el a)‖
        ≤ ‖τ.toGNS S_rem‖ * ‖A_el a‖ := norm_toGNS_mul_right_vn hτ S_rem (A_el a)
      _ ≤ (ε / (2 * M_norm)) * ‖A_el a‖ :=
          mul_le_mul_of_nonneg_right hS_rem_norm.le (norm_nonneg _)
      _ < (ε / (2 * M_norm)) * M_norm :=
          mul_lt_mul_of_pos_left (hA_lt_M a) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith [herr a])

end DyadicApproximation

section CanonicalDyadicTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- One finite-dimensional dyadic stage `M_{2^d}(ℂ) ⊆ M` in the inductive tower construction. -/
private structure DyadicStage (M : VonNeumannAlgebra H) where
  d : ℕ
  E : Fin (2 ^ d) → Fin (2 ^ d) → M
  hstar : ∀ i j, star (E i j) = E j i
  hmul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0
  hsum : ∑ i : Fin (2 ^ d), E i i = 1

/-- Concrete wrapper for `norm_toGNS_sub_condExp_le` on a von Neumann algebra `M`. -/
private lemma norm_toGNS_sub_condExp_vn {N : ℕ} (hN : 0 < N) {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {E : Fin N → Fin N → M}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = 1) (x : M) (B : Matrix (Fin N) (Fin N) ℂ) :
    ‖τ.toGNS (x - condExpMatrix E τ x)‖ ≤ ‖τ.toGNS (x - matrixUnitsMap E B)‖ :=
  norm_toGNS_sub_condExp_le hN hτ.map_mul_comm hτ.map_one hE_star hE_mul hE_sum x B

/-- Inductive step: given a dyadic stage `st` and target elements `y : ℕ → M`, construct a
strictly finer aligned dyadic stage `st'` whose coarsening recovers `st.E` exactly and which
approximates `y 0, ..., y n` within `2^{-(n + 1)}` in `‖·‖₂`. -/
private lemma exists_dyadicStage_step {D : M → ℝ≥0∞}
    (hM : M.IsInjective) (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (y : ℕ → M) (n : ℕ) (st : DyadicStage M) :
    ∃ (st' : DyadicStage M) (hd : st.d + 1 ≤ st'.d),
      coarsenMatrixUnitsLe (Nat.le_of_succ_le hd) st'.E = st.E ∧
      ∀ i : Fin (n + 1), ∃ B : Matrix (Fin (2 ^ st'.d)) (Fin (2 ^ st'.d)) ℂ,
        ‖τ.toGNS (y i - matrixUnitsMap st'.E B)‖ < (2 : ℝ)⁻¹ ^ (n + 1) := by
  let r : ℕ := 2 ^ st.d
  have hr : 0 < r := by positivity
  set M_y : ℝ := 1 + ∑ i : Fin (n + 1), ‖y i‖
  have hMy_pos : 0 < M_y := by
    have hnn : 0 ≤ ∑ i : Fin (n + 1), ‖y i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [M_y]; linarith
  have hy_lt : ∀ i : Fin (n + 1), ‖y i‖ < M_y := fun i ↦ by
    have hle : ‖y i‖ ≤ ∑ j : Fin (n + 1), ‖y j‖ :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ ‖y j.val‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    dsimp only [M_y]; linarith
  set η : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hη_pos : 0 < η := by positivity
  set ε_w : ℝ := η / (4 * M_y)
  have hεw_pos : 0 < ε_w := div_pos hη_pos (by positivity)
  set ε_ap : ℝ := min (η / 2) ((min 1 (ε_w / (250 * (r : ℝ) ^ 2))) ^ 2)
  have hεap_pos : 0 < ε_ap :=
    lt_min (half_pos hη_pos) (sq_pos_of_pos (lt_min one_pos (div_pos hεw_pos (by positivity))))
  let x : Fin (r + (n + 1)) → M := Fin.append (fun a : Fin r ↦ st.E a ⟨0, hr⟩) (fun i ↦ y i)
  obtain ⟨d', E_raw, B_raw, hd', hEr_star, hEr_mul, hEr_sum, hEr_ap⟩ :=
    exists_dyadic_matrixUnits_approx hM hT hτ hτ_proj x (st.d + 1) hεap_pos
  have hd_le : st.d ≤ d' := Nat.le_of_succ_le hd'
  have hm : 0 < 2 ^ (d' - st.d) := by positivity
  have hrm : 2 ^ st.d * 2 ^ (d' - st.d) = 2 ^ d' := by
    rw [← pow_add, Nat.add_sub_of_le hd_le]
  let E_prod : Fin (2 ^ st.d * 2 ^ (d' - st.d)) → Fin (2 ^ st.d * 2 ^ (d' - st.d)) → M :=
    fun p q ↦ E_raw (finCongr hrm p) (finCongr hrm q)
  obtain ⟨hEp_star, hEp_mul, hEp_sum, hEp_map⟩ :=
    matrixUnits_reindex_props (finCongr hrm) hEr_star hEr_mul hEr_sum
  have happrox_f : ∀ a : Fin r, ∃ B : Matrix (Fin (r * 2 ^ (d' - st.d)))
      (Fin (r * 2 ^ (d' - st.d))) ℂ,
      ‖τ.toGNS (st.E a ⟨0, hr⟩ - matrixUnitsMap E_prod B)‖ <
        (min 1 (ε_w / (250 * (r : ℝ) ^ 2))) ^ 2 := fun a ↦ by
    refine ⟨(B_raw (Fin.castAdd (n + 1) a)).reindex (finCongr hrm).symm (finCongr hrm).symm, ?_⟩
    rw [hEp_map (B_raw (Fin.castAdd (n + 1) a))]
    have h1 := hEr_ap (Fin.castAdd (n + 1) a)
    have hx : x (Fin.castAdd (n + 1) a) = st.E a ⟨0, hr⟩ := Fin.append_left _ _ a
    rw [hx] at h1
    exact h1.trans_le (min_le_right _ _)
  obtain ⟨w, E'_prod, hw_sw, _, hw_ap, hE'p_star, hE'p_mul, hE'p_sum, hE'p_align, hE'p_conj⟩ :=
    exists_unitary_conj_matrixUnits_into hT hτ hτ_proj hr hm st.hstar st.hmul st.hsum
      hEp_star hEp_mul hEp_sum hεw_pos happrox_f
  let E' : Fin (2 ^ d') → Fin (2 ^ d') → M :=
    fun p q ↦ E'_prod ((finCongr hrm).symm p) ((finCongr hrm).symm q)
  obtain ⟨hE'_star, hE'_mul, hE'_sum, hE'_map⟩ :=
    matrixUnits_reindex_props (finCongr hrm).symm hE'p_star hE'p_mul hE'p_sum
  have hcoarsen : coarsenMatrixUnitsLe hd_le E' = st.E :=
    coarsenMatrixUnitsLe_of_finProd hd_le hrm hE'p_align
  refine ⟨⟨d', E', hE'_star, hE'_mul, hE'_sum⟩, hd', hcoarsen, fun i ↦ ?_⟩
  let B_ce : Matrix (Fin (2 ^ d')) (Fin (2 ^ d')) ℂ := condExpMatrixCoeff E_raw τ (y i)
  let b_ce : M := condExpMatrix E_raw τ (y i)
  have hce_norm : ‖b_ce‖ ≤ ‖y i‖ :=
    norm_condExpMatrix_le (by positivity) hτ hEr_star hEr_mul hEr_sum (y i)
  have hce_ap : ‖τ.toGNS (y i - b_ce)‖ < η / 2 := by
    have h1 := norm_toGNS_sub_condExp_vn (by positivity) hτ hEr_star hEr_mul
      hEr_sum (y i) (B_raw (Fin.natAdd r i))
    have h2 := hEr_ap (Fin.natAdd r i)
    have hx : x (Fin.natAdd r i) = y i := Fin.append_right _ _ i
    rw [hx] at h2
    exact (h1.trans_lt h2).trans_le (min_le_left _ _)
  obtain ⟨B'_prod, hB'_prod⟩ := hE'p_conj (B_ce.reindex (finCongr hrm).symm (finCongr hrm).symm)
  rw [hEp_map B_ce] at hB'_prod
  let B' : Matrix (Fin (2 ^ d')) (Fin (2 ^ d')) ℂ :=
    B'_prod.reindex (finCongr hrm).symm.symm (finCongr hrm).symm.symm
  refine ⟨B', ?_⟩
  have hB'_eq : matrixUnitsMap E' B' = star w * b_ce * w := (hE'_map B'_prod).trans hB'_prod
  rw [hB'_eq]
  have hw_norm : ‖w‖ ≤ 1 := norm_le_one_of_partialIsometry (by rw [hw_sw, mul_one])
  exact norm_sub_conj_lt τ.toGNS (norm_toGNS_star_vn hτ) (norm_toGNS_mul_left_vn τ)
    (norm_toGNS_mul_right_vn hτ) hη_pos hMy_pos rfl (hy_lt i) hce_norm hw_norm hce_ap hw_ap

/-- Countable `‖·‖₂`-dense sequence in `M` obtained from separability of `τ.GNS`. -/
private lemma exists_dense_seq_toGNS [SeparableSpace H] {τ : M →ₚ[ℂ] ℂ}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    ∃ y : ℕ → M, Dense (Set.range (fun i ↦ τ.toGNS (y i))) := by
  have : SeparableSpace τ.GNS := separableSpace_gns happrox
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense τ.GNS
  obtain ⟨z, hz_eq⟩ := hS_cnt.exists_eq_range (hS_dense.nonempty)
  have hz_dense : DenseRange z := by rw [DenseRange, ← hz_eq]; exact hS_dense
  have hpick : ∀ p : ℕ × ℕ, ∃ a : M, ‖τ.toGNS a - z p.1‖ < ((p.2 : ℝ) + 1)⁻¹ := fun p ↦ by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp τ.denseRange_toGNS (z p.1) (((p.2 : ℝ) + 1)⁻¹)
      (by positivity)
    exact ⟨a, by rwa [dist_eq_norm, norm_sub_rev] at ha⟩
  choose y_pair hy_pair using hpick
  let eqP : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun n ↦ y_pair (eqP n), ?_⟩
  rw [Metric.dense_iff]
  intro ξ ε hε
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hz_dense ξ (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm_lt : ((m : ℝ) + 1)⁻¹ < ε / 2 := by
    rw [inv_lt_comm₀ (by positivity) (half_pos hε)]
    have h1 : 2 / ε = (ε / 2)⁻¹ := by field_simp
    linarith
  let n : ℕ := eqP.symm (i, m)
  refine ⟨τ.toGNS (y_pair (eqP n)), ?_, ⟨n, rfl⟩⟩
  rw [Metric.mem_ball]
  have h1 : dist (τ.toGNS (y_pair (eqP n))) (z i) < ε / 2 := by
    rw [dist_eq_norm, Equiv.apply_symm_apply]
    exact (hy_pair (i, m)).trans hm_lt
  calc dist (τ.toGNS (y_pair (eqP n))) ξ
      ≤ dist (τ.toGNS (y_pair (eqP n))) (z i) + dist (z i) ξ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (by rwa [dist_comm] at hi)
    _ = ε := add_halves ε

/-- **Canonical dyadic tower theorem**: every separable injective Type $\mathrm{II}_1$ factor
$(M, D)$ with faithful normal tracial state $\tau$ contains a nested sequence of unital dyadic
matrix-unit systems `E k : Fin (2 ^ k) → Fin (2 ^ k) → M` compatible with `matrixDoubling` whose
union is dense in the GNS Hilbert space `τ.GNS`. -/
theorem exists_canonical_dyadic_tower [SeparableSpace H] {D : M → ℝ≥0∞}
    (hM : M.IsInjective) (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    ∃ (E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M),
      (∀ k i j, star (E k i j) = E k j i) ∧
      (∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0) ∧
      (∀ k, ∑ i : Fin (2 ^ k), E k i i = 1) ∧
      (∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X) ∧
      Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
        τ.toGNS (matrixUnitsMap (E k) X))) := by
  obtain ⟨y, hy_dense⟩ := exists_dense_seq_toGNS happrox
  let st₀ : DyadicStage M :=
    { d := 0
      E := fun _ _ ↦ 1
      hstar := fun _ _ ↦ star_one M
      hmul := fun _ j p _ ↦ by
        have hjp : j = p := Fin.ext (by
          have hj : j.val < 1 := j.isLt
          have hp : p.val < 1 := p.isLt
          omega)
        simp [hjp]
      hsum := by simp }
  let stepFn : (n : ℕ) → DyadicStage M → DyadicStage M := fun n st ↦
    Classical.choose (exists_dyadicStage_step hM hT hτ hτ_proj y n st)
  have hstep_spec : ∀ n st,
      ∃ hd : st.d + 1 ≤ (stepFn n st).d,
        coarsenMatrixUnitsLe (Nat.le_of_succ_le hd) (stepFn n st).E = st.E ∧
        ∀ i : Fin (n + 1), ∃ B : Matrix (Fin (2 ^ (stepFn n st).d))
            (Fin (2 ^ (stepFn n st).d)) ℂ,
          ‖τ.toGNS (y i - matrixUnitsMap (stepFn n st).E B)‖ < (2 : ℝ)⁻¹ ^ (n + 1) :=
    fun n st ↦ Classical.choose_spec (exists_dyadicStage_step hM hT hτ hτ_proj y n st)
  let seq : ℕ → DyadicStage M := Nat.rec st₀ stepFn
  have hstep_d : ∀ n, (seq n).d + 1 ≤ (seq (n + 1)).d := fun n ↦
    (hstep_spec n (seq n)).choose
  have hstep_coarsen : ∀ n,
      coarsenMatrixUnitsLe (Nat.le_of_succ_le (hstep_d n)) (seq (n + 1)).E = (seq n).E :=
    fun n ↦ (hstep_spec n (seq n)).choose_spec.1
  have hstep_ap : ∀ n (i : Fin (n + 1)),
      ∃ B : Matrix (Fin (2 ^ (seq (n + 1)).d)) (Fin (2 ^ (seq (n + 1)).d)) ℂ,
        ‖τ.toGNS (y i - matrixUnitsMap (seq (n + 1)).E B)‖ < (2 : ℝ)⁻¹ ^ (n + 1) :=
    fun n ↦ (hstep_spec n (seq n)).choose_spec.2
  have hn_le_d : ∀ n, n ≤ (seq n).d := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep_d n))
  have hd_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).d ≤ (seq n).d := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | @step n _ ih => exact ih.trans (Nat.le_of_succ_le (hstep_d n))
  have hcoarsen_le : ∀ {m n : ℕ} (hmn : m ≤ n),
      coarsenMatrixUnitsLe (hd_mono hmn) (seq n).E = (seq m).E := by
    intro m n hmn
    induction hmn with
    | refl => exact coarsenMatrixUnitsLe_refl _ _
    | @step n hmn ih =>
        calc coarsenMatrixUnitsLe (hd_mono (Nat.le_succ_of_le hmn)) (seq (n + 1)).E
            = coarsenMatrixUnitsLe (hd_mono hmn)
                (coarsenMatrixUnitsLe (Nat.le_of_succ_le (hstep_d n)) (seq (n + 1)).E) :=
              (coarsenMatrixUnitsLe_trans _ _ _).symm
          _ = coarsenMatrixUnitsLe (hd_mono hmn) (seq n).E := by rw [hstep_coarsen n]
          _ = (seq m).E := ih
  let E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M :=
    fun k ↦ coarsenMatrixUnitsLe (hn_le_d k) (seq k).E
  refine ⟨E,
    fun k i j ↦ coarsenMatrixUnitsLe_star (hn_le_d k) (seq k).hstar i j,
    fun k i j p q ↦ coarsenMatrixUnitsLe_mul (hn_le_d k) (seq k).hmul i j p q,
    fun k ↦ coarsenMatrixUnitsLe_sum (hn_le_d k) (seq k).hsum, ?_, ?_⟩
  · intro k X
    rw [matrixUnitsMap_matrixDoubling]
    have hE_compat : coarsenMatrixUnitsLe (Nat.le_succ k) (E (k + 1)) = E k := by
      dsimp only [E]
      rw [coarsenMatrixUnitsLe_trans (Nat.le_succ k) (hn_le_d (k + 1)) (seq (k + 1)).E]
      calc coarsenMatrixUnitsLe ((Nat.le_succ k).trans (hn_le_d (k + 1))) (seq (k + 1)).E
          = coarsenMatrixUnitsLe (hn_le_d k)
              (coarsenMatrixUnitsLe (Nat.le_of_succ_le (hstep_d k)) (seq (k + 1)).E) :=
            (coarsenMatrixUnitsLe_trans (hn_le_d k) (Nat.le_of_succ_le (hstep_d k)) _).symm
        _ = coarsenMatrixUnitsLe (hn_le_d k) (seq k).E := by rw [hstep_coarsen k]
    rw [hE_compat]
  · rw [Metric.dense_iff]
    intro ξ ε hε
    obtain ⟨_, hi₀, ⟨i₀, rfl⟩⟩ := Metric.dense_iff.mp hy_dense ξ (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
    let n : ℕ := max i₀ N₁
    have hi₀_lt : i₀ < n + 1 := Nat.lt_succ_of_le (le_max_left i₀ N₁)
    have h2n_lt : (2 : ℝ)⁻¹ ^ (n + 1) < ε / 2 := by
      have h1 : (2 : ℝ) / ε < (2 ^ (n + 1) : ℝ) := by
        have hN_le : N₁ < 2 ^ (n + 1) :=
          lt_of_le_of_lt (le_max_right i₀ N₁) (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)
        exact hN₁.trans (by exact_mod_cast hN_le)
      rw [inv_pow, inv_lt_comm₀ (by positivity) (half_pos hε)]
      have h2 : (ε / 2)⁻¹ = 2 / ε := by field_simp
      rwa [h2]
    obtain ⟨B, hB⟩ := hstep_ap n ⟨i₀, hi₀_lt⟩
    let d' : ℕ := (seq (n + 1)).d
    have hEd' : E d' = (seq (n + 1)).E := by
      have hle : n + 1 ≤ d' := hn_le_d (n + 1)
      have h1 := hcoarsen_le hle
      exact h1
    refine ⟨τ.toGNS (matrixUnitsMap (E d') B), ?_,
      Set.mem_iUnion.mpr ⟨d', ⟨B, rfl⟩⟩⟩
    rw [Metric.mem_ball, hEd']
    have hdist1 : dist (τ.toGNS (matrixUnitsMap (seq (n + 1)).E B)) (τ.toGNS (y i₀)) < ε / 2 := by
      rw [dist_eq_norm, norm_sub_rev, ← map_sub]
      exact hB.trans h2n_lt
    calc dist (τ.toGNS (matrixUnitsMap (seq (n + 1)).E B)) ξ
        ≤ dist (τ.toGNS (matrixUnitsMap (seq (n + 1)).E B)) (τ.toGNS (y i₀)) +
            dist (τ.toGNS (y i₀)) ξ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist1 (by rwa [Metric.mem_ball] at hi₀)
      _ = ε := add_halves ε

end CanonicalDyadicTower

end VonNeumannAlgebra
