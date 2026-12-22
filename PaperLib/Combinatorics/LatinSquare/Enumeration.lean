module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.MatchingEnumeration.Bregman
public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact Enumeration and Permanent Bounds for Latin Rectangles and Latin Squares

Enumerative combinatorics and asymptotic permanent bounds for finite Latin rectangles and Latin
squares:

1. **Rectangular Matrix Permanents (`Matrix.rectPermanent`)**: permanent
   $\mathrm{perm}(A) = \sum_{\sigma : \iota \hookrightarrow \kappa} \prod_i A_{i, \sigma(i)}$
   for rectangular matrices, identification with `Matrix.permanent` on square matrices, vanishing
   under dimension overflow, and indicator-matrix embedding counts.
2. **Shao–Wei Inclusion–Exclusion Enumeration (`LatinSquare.shaoWei_rectCount`,
   `LatinSquare.shaoWei_squareCount`)**: exact inclusion–exclusion formulas for the number
   $L(k \times n)$ of $k \times n$ Latin rectangles ($1 \le k \le n$) and the number $L(n)$ of
   order-$n$ Latin squares in terms of $\{0, 1\}$-matrix zero counts and permanents.
3. **Reduced Latin Squares and Small-Order Exact Counts (`LatinSquare.equivPermProdReduced`,
   `LatinSquare.squareCount_fin_zero`, `LatinSquare.squareCount_fin_one`,
   `LatinSquare.squareCount_fin_two`, `LatinSquare.squareCount_fin_three`,
   `LatinSquare.squareCount_fin_four`)**: reduction factorization $L(n) = n! (n - 1)! R_n$ for
   $n \ge 1$ and exact values $L(0) = 1$, $L(1) = 1$, $L(2) = 2$, $L(3) = 12$, and $L(4) = 576$.
4. **Row-by-Row Recurrences and Dénes–Keedwell / Brégman–Minc Bounds
   (`LatinSquare.denesKeedwell_lower_bound`, `LatinSquare.bregman_upper_bound`,
   `LatinSquare.squareCount_le_factorial_succ_div_two_pow`)**: proof of
   \[
     \frac{(n!)^{2n}}{n^{n^2}} \le L(n) \le \prod_{j=1}^n (j!)^{n/j}
     \le \left(\frac{(n+1)!}{2^n}\right)^n
   \]
   for all $n \ge 1$ via Egorychev–Falikman / van der Waerden and Brégman–Minc permanent bounds,
   together with monotonicity of the Dénes–Keedwell lower bound.

## Main declarations

- `Matrix.rectPermanent`, `Matrix.rectPermanent_def`, `Matrix.rectPermanent_isEmpty`,
  `Matrix.rectPermanent_zero`, `Matrix.rectPermanent_eq_zero_of_card_lt`,
  `Matrix.rectPermanent_eq_permanent`, `Matrix.rectPermanent_indicator_eq_card`.
- `LatinSquare.rectCount`, `LatinSquare.rectCount_def`, `LatinSquare.squareCount`,
  `LatinSquare.squareCount_def`, `LatinSquare.congrEquiv`, `LatinSquare.squareCount_eq_of_equiv`,
  `LatinSquare.equivLatinRectangle`, `LatinSquare.rectCount_self`, `LatinSquare.rectCount_zero`.
- `Matrix.zeroEntryCount`, `Matrix.zeroEntryCount_def`, `LatinSquare.shaoWei_rectCount`,
  `LatinSquare.shaoWei_squareCount`.
- `LatinSquare.equivPermProdReduced`, `LatinSquare.squareCount_eq_factorial_mul_reduced`,
  `LatinSquare.squareCount_fin_zero`, `LatinSquare.squareCount_fin_one`,
  `LatinSquare.squareCount_fin_two`, `LatinSquare.squareCount_fin_three`,
  `LatinSquare.squareCount_fin_four`.
- `LatinSquare.availMatrix`, `LatinSquare.availMatrix_apply`, `LatinSquare.sum_col_availMatrix`,
  `LatinSquare.sum_row_availMatrix`, `LatinSquare.rectCount_succ_lower`,
  `LatinSquare.rectCount_succ_upper`, `LatinSquare.pow_two_mul_factorial_le_squareCount_mul_pow`,
  `LatinSquare.denesKeedwell_lower_bound`, `LatinSquare.denesKeedwellLower`,
  `LatinSquare.denesKeedwellLower_mono`, `LatinSquare.bregman_upper_bound`,
  `LatinSquare.squareCount_le_factorial_succ_div_two_pow`,
  `LatinSquare.squareCount_mul_two_pow_le_factorial_succ_pow`.

## References

* Satish Kumar, Harshdeep Singh, Indivar Gupta, Ashok Ji Gupta, *Symmetric Encryption Scheme
  Based on Quasigroup Using Chained Mode of Operation*, arXiv:2408.04490 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Equiv Finset

namespace Matrix

section RectPermanent

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]

/-- Rectangular permanent $\mathrm{perm}(A) = \sum_{\sigma : \iota \hookrightarrow \kappa}
\prod_i A_{i, \sigma(i)}$ of a matrix `A : Matrix ι κ R`. -/
noncomputable def rectPermanent (A : Matrix ι κ R) : R :=
  ∑ σ : ι ↪ κ, ∏ i, A i (σ i)

/-- Definitional unfolding of `Matrix.rectPermanent`. -/
lemma rectPermanent_def (A : Matrix ι κ R) :
    A.rectPermanent = ∑ σ : ι ↪ κ, ∏ i, A i (σ i) :=
  rfl

/-- On an empty row index type, the rectangular permanent equals `1`. -/
@[simp]
theorem rectPermanent_isEmpty [IsEmpty ι] (A : Matrix ι κ R) : A.rectPermanent = 1 := by
  simp [rectPermanent_def]

/-- On a nonempty row index type, the rectangular permanent of the zero matrix is `0`. -/
@[simp]
theorem rectPermanent_zero [Nonempty ι] : (0 : Matrix ι κ R).rectPermanent = 0 := by
  simp [rectPermanent_def]

/-- When `Fintype.card κ < Fintype.card ι`, there are no embeddings `ι ↪ κ`, so the rectangular
permanent is `0`. -/
theorem rectPermanent_eq_zero_of_card_lt (h : Fintype.card κ < Fintype.card ι)
    (A : Matrix ι κ R) : A.rectPermanent = 0 := by
  let _ : IsEmpty (ι ↪ κ) := Function.Embedding.isEmpty_of_card_lt h
  simp [rectPermanent_def]

/-- On square matrices, `Matrix.rectPermanent` agrees with `Matrix.permanent`. -/
@[simp]
theorem rectPermanent_eq_permanent [DecidableEq ι] (A : Matrix ι ι R) :
    A.rectPermanent = A.permanent := by
  rw [rectPermanent_def, permanent]
  let e : Equiv.Perm ι ≃ (ι ↪ ι) :=
    { toFun := fun σ ↦ σ.symm.toEmbedding
      invFun := fun f ↦ (Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)).symm
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp }
  refine (Fintype.sum_equiv e (fun σ : Equiv.Perm ι ↦ ∏ i, A (σ i) i)
    (fun τ : ι ↪ ι ↦ ∏ i, A i (τ i)) fun σ ↦ ?_).symm
  refine Fintype.prod_equiv σ (fun i ↦ A (σ i) i) (fun j ↦ A j (σ.symm j)) fun i ↦ ?_
  simp

/-- The rectangular permanent of the `ℕ`-valued indicator matrix of `S : Finset (ι × κ)` counts
injections `σ : ι ↪ κ` whose graph lies in `S`. -/
theorem rectPermanent_indicator_eq_card [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) :
    (Matrix.of fun i j ↦ if (i, j) ∈ S then (1 : ℕ) else 0).rectPermanent =
      (Finset.univ.filter fun σ : ι ↪ κ ↦ ∀ i, (i, σ i) ∈ S).card := by
  rw [rectPermanent_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : ∀ i, (i, σ i) ∈ S
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Number of zero entries in a `{0, 1}`-valued matrix `A : Matrix ι κ (Fin 2)`. -/
def zeroEntryCount (A : Matrix ι κ (Fin 2)) : ℕ :=
  (Finset.univ.filter fun p : ι × κ ↦ A p.1 p.2 = 0).card

/-- Definitional unfolding of `Matrix.zeroEntryCount`. -/
lemma zeroEntryCount_def (A : Matrix ι κ (Fin 2)) :
    A.zeroEntryCount = (Finset.univ.filter fun p : ι × κ ↦ A p.1 p.2 = 0).card :=
  rfl

end RectPermanent

end Matrix

namespace LatinSquare

section Counting

/-- The number of `k × n` Latin rectangles over `Fin n`. -/
noncomputable def rectCount (k n : ℕ) : ℕ :=
  Nat.card {R : Fin k → Fin n → Fin n // IsLatinRectangle R}

/-- Definitional unfolding of `LatinSquare.rectCount`. -/
lemma rectCount_def (k n : ℕ) :
    rectCount k n = Nat.card {R : Fin k → Fin n → Fin n // IsLatinRectangle R} :=
  rfl

/-- The number of Latin squares on carrier `α`. -/
noncomputable def squareCount (α : Type*) : ℕ :=
  Nat.card (LatinSquare α)

/-- Definitional unfolding of `LatinSquare.squareCount`. -/
lemma squareCount_def (α : Type*) : squareCount α = Nat.card (LatinSquare α) := rfl

/-- Transport of bundled Latin squares along a carrier equivalence `e : α ≃ β`. -/
def congrEquiv {α β : Type*} (e : α ≃ β) : LatinSquare α ≃ LatinSquare β where
  toFun L :=
    { toFun := fun i j ↦ e (L (e.symm i) (e.symm j))
      row_bijective :=
        fun i ↦ e.bijective.comp ((L.row_bijective (e.symm i)).comp e.symm.bijective)
      col_bijective :=
        fun j ↦ e.bijective.comp ((L.col_bijective (e.symm j)).comp e.symm.bijective) }
  invFun M :=
    { toFun := fun i j ↦ e.symm (M (e i) (e j))
      row_bijective := fun i ↦ e.symm.bijective.comp ((M.row_bijective (e i)).comp e.bijective)
      col_bijective := fun j ↦ e.symm.bijective.comp ((M.col_bijective (e j)).comp e.bijective) }
  left_inv L := by ext i j; simp
  right_inv M := by ext i j; simp

@[simp]
theorem congrEquiv_apply {α β : Type*} (e : α ≃ β) (L : LatinSquare α) (i j : β) :
    congrEquiv e L i j = e (L (e.symm i) (e.symm j)) :=
  rfl

@[simp]
theorem congrEquiv_symm_apply {α β : Type*} (e : α ≃ β) (M : LatinSquare β) (i j : α) :
    (congrEquiv e).symm M i j = e.symm (M (e i) (e j)) :=
  rfl

/-- Equivalent carrier types admit the same number of Latin squares. -/
theorem squareCount_eq_of_equiv {α β : Type*} (e : α ≃ β) : squareCount α = squareCount β :=
  Nat.card_congr (congrEquiv e)

/-- On `Fin n`, bundled Latin squares are equivalent to `n × n` Latin rectangles. -/
def equivLatinRectangle (n : ℕ) :
    LatinSquare (Fin n) ≃ {R : Fin n → Fin n → Fin n // IsLatinRectangle R} where
  toFun L := ⟨L.toFun, L.isLatinSquare.isLatinRectangle⟩
  invFun R := ofIsLatinRectangle R.property
  left_inv L := by ext i j; rfl
  right_inv R := by ext i j; rfl

@[simp]
theorem equivLatinRectangle_apply (n : ℕ) (L : LatinSquare (Fin n)) (i j : Fin n) :
    (equivLatinRectangle n L).val i j = L i j :=
  rfl

@[simp]
theorem equivLatinRectangle_symm_apply (n : ℕ)
    (R : {R : Fin n → Fin n → Fin n // IsLatinRectangle R}) (i j : Fin n) :
    ((equivLatinRectangle n).symm R) i j = R.val i j :=
  rfl

/-- The number of `n × n` Latin rectangles over `Fin n` equals `LatinSquare.squareCount (Fin n)`. -/
@[simp]
theorem rectCount_self (n : ℕ) : rectCount n n = squareCount (Fin n) :=
  (Nat.card_congr (equivLatinRectangle n)).symm

/-- For every `n`, there is a unique empty `0 × n` Latin rectangle. -/
@[simp]
theorem rectCount_zero (n : ℕ) : rectCount 0 n = 1 := by
  rw [rectCount_def]
  let _ : Unique {R : Fin 0 → Fin n → Fin n // IsLatinRectangle R} :=
    { default := ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩⟩
      uniq := fun ⟨R, _⟩ ↦ by ext i; exact Fin.elim0 i }
  exact Nat.card_unique

end Counting

/-! ### Shao–Wei Inclusion–Exclusion Formula -/

section ShaoWei

private noncomputable def rectEquivDisjointEmbeddings (k n : ℕ) :
    {R : Fin k → Fin n → Fin n // IsLatinRectangle R} ≃
      {f : Fin n → (Fin k ↪ Fin n) // ∀ s₁ s₂ i, s₁ ≠ s₂ → f s₁ i ≠ f s₂ i} where
  toFun R :=
    { val := fun s ↦
        { toFun := fun i ↦
            (Equiv.ofBijective (R.val i) (Finite.injective_iff_bijective.mp
                (R.property.1 i))).symm s
          inj' := fun i₁ i₂ h ↦ by
            set e₁ := Equiv.ofBijective (R.val i₁) (Finite.injective_iff_bijective.mp
                (R.property.1 i₁))
            set e₂ := Equiv.ofBijective (R.val i₂) (Finite.injective_iff_bijective.mp
                (R.property.1 i₂))
            have h1 : R.val i₁ (e₁.symm s) = s := e₁.apply_symm_apply s
            have h2 : R.val i₂ (e₂.symm s) = s := e₂.apply_symm_apply s
            dsimp only at h
            rw [h] at h1
            exact R.property.2 (e₂.symm s) (h1.trans h2.symm) }
      property := fun s₁ s₂ i hs h ↦ by
        set e := Equiv.ofBijective (R.val i) (Finite.injective_iff_bijective.mp (R.property.1 i))
        have h1 : R.val i (e.symm s₁) = s₁ := e.apply_symm_apply s₁
        have h2 : R.val i (e.symm s₂) = s₂ := e.apply_symm_apply s₂
        have h' : e.symm s₁ = e.symm s₂ := h
        rw [h'] at h1
        exact hs (h1.symm.trans h2) }
  invFun f :=
    { val := fun i ↦
        (Equiv.ofBijective (fun s ↦ f.val s i)
          (Finite.injective_iff_bijective.mp
            fun s₁ s₂ h ↦ by_contra fun hs ↦ f.property s₁ s₂ i hs h)).symm
      property :=
        ⟨fun i ↦ (Equiv.ofBijective (fun s ↦ f.val s i) _).symm.injective,
         fun j i₁ i₂ h ↦ by
           set e₁ := Equiv.ofBijective (fun s ↦ f.val s i₁)
             (Finite.injective_iff_bijective.mp
               fun s₁ s₂ h' ↦ by_contra fun hs ↦ f.property s₁ s₂ i₁ hs h')
           set e₂ := Equiv.ofBijective (fun s ↦ f.val s i₂)
             (Finite.injective_iff_bijective.mp
               fun s₁ s₂ h' ↦ by_contra fun hs ↦ f.property s₁ s₂ i₂ hs h')
           have h1 : f.val (e₁.symm j) i₁ = j := e₁.apply_symm_apply j
           have h2 : f.val (e₂.symm j) i₂ = j := e₂.apply_symm_apply j
           dsimp only at h
           rw [h] at h1
           exact (f.val (e₂.symm j)).injective (h1.trans h2.symm)⟩ }
  left_inv R := Subtype.ext (funext fun i ↦ funext fun j ↦ by
    dsimp only
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    exact ((Equiv.ofBijective (R.val i)
      (Finite.injective_iff_bijective.mp (R.property.1 i))).symm_apply_apply j).symm)
  right_inv f := Subtype.ext (funext fun s ↦ Function.Embedding.ext fun i ↦ by
    have hinj : Function.Injective fun s' ↦ f.val s' i :=
      fun s₁ s₂ h' ↦ by_contra fun hs ↦ f.property s₁ s₂ i hs h'
    let e := Equiv.ofBijective (fun s' ↦ f.val s' i) (Finite.injective_iff_bijective.mp hinj)
    have hbij : Function.Bijective (fun s' ↦ (e.symm s' : Fin n)) := e.symm.bijective
    change (Equiv.ofBijective (fun s' ↦ (e.symm s' : Fin n)) hbij).symm s = f.val s i
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    exact (e.symm_apply_apply s).symm)

private lemma factorial_mul_choose_rectPermanent_eq_card {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) (Fin 2)) :
    n.factorial * Nat.choose (A.map fun x ↦ (x : ℕ)).rectPermanent n =
      (Finset.univ.filter fun f : Fin n → (Fin k ↪ Fin n) ↦
        Function.Injective f ∧ ∀ s i, A i (f s i) = 1).card := by
  let E : Finset (Fin k ↪ Fin n) :=
    Finset.univ.filter fun σ : Fin k ↪ Fin n ↦ ∀ i, A i (σ i) = 1
  have hperm : (A.map fun x ↦ (x : ℕ)).rectPermanent = E.card := by
    rw [Matrix.rectPermanent_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : ∀ i, A i (σ i) = 1
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      have h0 : (A i₀ (σ i₀)).val = 0 := by omega
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h0])
  rw [hperm, ← Nat.descFactorial_eq_factorial_mul_choose, ← Fintype.card_coe E]
  have hemb : (Fintype.card ↥E).descFactorial n = Fintype.card (Fin n ↪ ↥E) := by simp
  let φEquiv : (Fin n ↪ ↥E) ≃
      {f : Fin n → (Fin k ↪ Fin n) // Function.Injective f ∧ ∀ s i, A i (f s i) = 1} :=
    { toFun := fun φ ↦
        ⟨fun s ↦ (φ s).val,
         ⟨fun s₁ s₂ h ↦ φ.injective (Subtype.ext h),
          fun s ↦ (Finset.mem_filter.mp (φ s).property).2⟩⟩
      invFun := fun f ↦
        ⟨fun s ↦ ⟨f.val s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property.2 s⟩⟩,
         fun s₁ s₂ h ↦ f.property.1 (congrArg Subtype.val h)⟩
      left_inv := fun φ ↦ by ext s; rfl
      right_inv := fun f ↦ by ext s; rfl }
  rw [hemb, Fintype.card_congr φEquiv, Fintype.card_subtype]

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ Z ∈ S.powerset, (-1 : ℤ) ^ Z.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha _ =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro Z hZ1 hZ2
      obtain ⟨Z', _, rfl⟩ := Finset.mem_image.mp hZ2
      exact ha (Finset.mem_powerset.mp hZ1 (Finset.mem_insert_self a Z'))
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ h
      have h1 : a ∉ Z₁ := fun h' ↦ ha (Finset.mem_powerset.mp hZ₁ h')
      have h2 : a ∉ Z₂ := fun h' ↦ ha (Finset.mem_powerset.mp hZ₂ h')
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_insert] at hx
      rcases eq_or_ne x a with rfl | hxa
      · exact ⟨fun h' ↦ absurd h' h1, fun h' ↦ absurd h' h2⟩
      · simpa [hxa] using hx
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hneg : (∑ Z ∈ S.powerset, (-1 : ℤ) ^ (insert a Z).card) =
        - ∑ Z ∈ S.powerset, (-1 : ℤ) ^ Z.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Z hZ ↦ ?_
      have haZ : a ∉ Z := fun h' ↦ ha (Finset.mem_powerset.mp hZ h')
      rw [Finset.card_insert_of_notMem haZ, pow_succ]
      ring
    rw [hneg, add_neg_cancel]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_nonempty a S).ne_empty).symm

private lemma sum_neg_one_pow_zeroEntryCount_eq {k n : ℕ} (U : Finset (Fin k × Fin n)) :
    ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin k) (Fin n) (Fin 2) ↦
        ∀ p ∈ U, A p.1 p.2 = 1), (-1 : ℤ) ^ A.zeroEntryCount =
      if U = Finset.univ then 1 else 0 := by
  let e : {A : Matrix (Fin k) (Fin n) (Fin 2) // ∀ p ∈ U, A p.1 p.2 = 1} ≃
      (Uᶜ : Finset (Fin k × Fin n)).powerset :=
    { toFun := fun A ↦
        ⟨Finset.univ.filter fun p ↦ A.val p.1 p.2 = 0,
         Finset.mem_powerset.mpr fun p hp ↦ by
           rw [Finset.mem_compl]
           intro hpU
           have h1 : A.val p.1 p.2 = 1 := A.property p hpU
           have h0 : A.val p.1 p.2 = 0 := (Finset.mem_filter.mp hp).2
           rw [h1] at h0
           exact absurd h0 (by decide)⟩
      invFun := fun Z ↦
        ⟨Matrix.of fun i j ↦ if (i, j) ∈ Z.val then 0 else 1,
         fun p hp ↦ by
           have hpZ : p ∉ Z.val := fun h ↦
             (Finset.mem_compl.mp (Finset.mem_powerset.mp Z.property h)) hp
           simp [hpZ]⟩
      left_inv := fun A ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        dsimp
        split_ifs with h
        · exact (Finset.mem_filter.mp h).2.symm
        · have hne : A.val i j ≠ 0 :=
            fun h0 ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          obtain ⟨v, hv⟩ : ∃ v : Fin 2, A.val i j = v := ⟨A.val i j, rfl⟩
          fin_cases v
          · exact absurd hv hne
          · exact hv.symm)
      right_inv := fun Z ↦ Subtype.ext (Finset.ext fun ⟨i, j⟩ ↦ by simp) }
  have hsum : (∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin k) (Fin n) (Fin 2) ↦
      ∀ p ∈ U, A p.1 p.2 = 1), (-1 : ℤ) ^ A.zeroEntryCount) =
      ∑ Z ∈ (Uᶜ : Finset (Fin k × Fin n)).powerset, (-1 : ℤ) ^ Z.card := by
    refine Finset.sum_bij (fun A _ ↦ Finset.univ.filter fun p ↦ A p.1 p.2 = 0)
      (fun A hA ↦ (e ⟨A, (Finset.mem_filter.mp hA).2⟩).property)
      (fun A₁ hA₁ A₂ hA₂ h ↦ congrArg Subtype.val
        (@Equiv.injective _ _ e ⟨A₁, (Finset.mem_filter.mp hA₁).2⟩
          ⟨A₂, (Finset.mem_filter.mp hA₂).2⟩ (Subtype.ext h)))
      (fun Z hZ ↦ ⟨(e.symm ⟨Z, hZ⟩).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm ⟨Z, hZ⟩).property⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨Z, hZ⟩)⟩)
      (fun A _ ↦ by simp [Matrix.zeroEntryCount_def])
  rw [hsum, sum_powerset_neg_one_pow_card]
  by_cases hU : U = Finset.univ
  · subst hU; simp
  · have hUc : (Uᶜ : Finset (Fin k × Fin n)) ≠ ∅ := by simpa using hU
    simp [hU, hUc]

private lemma union_graphs_eq_univ_iff_disjoint {k n : ℕ} (hk : 0 < k)
    (f : Fin n → (Fin k ↪ Fin n)) :
    (Finset.univ.biUnion fun s : Fin n ↦ Finset.univ.image fun i : Fin k ↦ (i, f s i)) =
        Finset.univ ↔
      Function.Injective f ∧ ∀ s₁ s₂ i, s₁ ≠ s₂ → f s₁ i ≠ f s₂ i := by
  have huniv_iff : (Finset.univ.biUnion fun s : Fin n ↦
      Finset.univ.image fun i : Fin k ↦ (i, f s i)) = Finset.univ ↔
      ∀ i : Fin k, Function.Surjective (fun s : Fin n ↦ f s i) := by
    rw [Finset.eq_univ_iff_forall]
    constructor
    · intro h i j
      obtain ⟨s, _, hij⟩ := Finset.mem_biUnion.mp (h (i, j))
      obtain ⟨i', _, hij'⟩ := Finset.mem_image.mp hij
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij'
      exact ⟨s, rfl⟩
    · intro h ⟨i, j⟩
      obtain ⟨s, hs⟩ := h i j
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext rfl hs⟩⟩
  rw [huniv_iff]
  have hinj_iff : (∀ i : Fin k, Function.Surjective (fun s : Fin n ↦ f s i)) ↔
      ∀ s₁ s₂ i, s₁ ≠ s₂ → f s₁ i ≠ f s₂ i := by
    refine ⟨fun hsurj s₁ s₂ i hs hfeq ↦ ?_, fun hdisj i ↦ ?_⟩
    · exact hs ((Finite.injective_iff_surjective (f := fun s : Fin n ↦ f s i)).mpr (hsurj i) hfeq)
    · exact Finite.injective_iff_surjective.mp fun s₁ s₂ hfeq ↦
        by_contra fun hs ↦ hdisj s₁ s₂ i hs hfeq
  rw [hinj_iff]
  refine ⟨fun hdisj ↦ ⟨fun s₁ s₂ hf ↦ by_contra fun hs ↦ ?_, hdisj⟩, fun h ↦ h.2⟩
  exact hdisj s₁ s₂ ⟨0, hk⟩ hs (congrArg (fun φ ↦ φ ⟨0, hk⟩) hf)

/-- **Shao–Wei Formula for Latin Rectangles**: for `0 < k` (in particular `0 < k ≤ n`), the
number of `k × n` Latin rectangles over `Fin n` is
\[
  L(k \times n) = n! \sum_{A \in \{0, 1\}^{k \times n}}
    (-1)^{\tau_0(A)} \binom{\mathrm{perm}(A)}{n}.
\] -/
theorem shaoWei_rectCount {k n : ℕ} (hk : 0 < k) :
    (rectCount k n : ℤ) =
      (n.factorial : ℤ) * ∑ A : Matrix (Fin k) (Fin n) (Fin 2),
        (-1 : ℤ) ^ A.zeroEntryCount *
          (Nat.choose (A.map fun x ↦ (x : ℕ)).rectPermanent n : ℤ) := by
  classical
  let F : Finset (Fin n → (Fin k ↪ Fin n)) :=
    Finset.univ.filter fun f : Fin n → (Fin k ↪ Fin n) ↦ Function.Injective f
  let U : (Fin n → (Fin k ↪ Fin n)) → Finset (Fin k × Fin n) := fun f ↦
    Finset.univ.biUnion fun s : Fin n ↦ Finset.univ.image fun i : Fin k ↦ (i, f s i)
  have hmemU : ∀ (A : Matrix (Fin k) (Fin n) (Fin 2)) (f : Fin n → (Fin k ↪ Fin n)),
      (∀ s i, A i (f s i) = 1) ↔ ∀ p ∈ U f, A p.1 p.2 = 1 := by
    intro A f
    constructor
    · intro h ⟨i, j⟩ hp
      obtain ⟨s, _, hij⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨i', _, hij'⟩ := Finset.mem_image.mp hij
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij'
      exact h s i'
    · intro h s i
      exact h (i, f s i) (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  have hstep1 :
      (n.factorial : ℤ) * ∑ A : Matrix (Fin k) (Fin n) (Fin 2),
        (-1 : ℤ) ^ A.zeroEntryCount *
          (Nat.choose (A.map fun x ↦ (x : ℕ)).rectPermanent n : ℤ) =
      ∑ A : Matrix (Fin k) (Fin n) (Fin 2),
        ∑ f ∈ F, if ∀ p ∈ U f, A p.1 p.2 = 1 then (-1 : ℤ) ^ A.zeroEntryCount else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [mul_left_comm, ← Nat.cast_mul, factorial_mul_choose_rectPermanent_eq_card A,
      Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    have hsplit : (∑ f : Fin n → (Fin k ↪ Fin n), (-1 : ℤ) ^ A.zeroEntryCount *
          ((if Function.Injective f ∧ ∀ s i, A i (f s i) = 1 then 1 else 0 : ℕ) : ℤ)) =
        ∑ f ∈ F, if ∀ p ∈ U f, A p.1 p.2 = 1 then (-1 : ℤ) ^ A.zeroEntryCount else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [hmemU]
      split_ifs <;> simp_all
    exact hsplit
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      (∑ f ∈ F, ∑ A : Matrix (Fin k) (Fin n) (Fin 2),
        if ∀ p ∈ U f, A p.1 p.2 = 1 then (-1 : ℤ) ^ A.zeroEntryCount else 0) =
      ((F.filter fun f ↦ U f = Finset.univ).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter (p := fun A : Matrix (Fin k) (Fin n) (Fin 2) ↦
      ∀ p ∈ U f, A p.1 p.2 = 1), sum_neg_one_pow_zeroEntryCount_eq (U f)]
    split_ifs <;> simp
  rw [hstep2]
  congr 1
  have hfilter_eq : (F.filter fun f ↦ U f = Finset.univ) =
      Finset.univ.filter fun f : Fin n → (Fin k ↪ Fin n) ↦
        ∀ s₁ s₂ i, s₁ ≠ s₂ → f s₁ i ≠ f s₂ i := by
    ext f
    have hinj_of_disj : (∀ s₁ s₂ i, s₁ ≠ s₂ → f s₁ i ≠ f s₂ i) → Function.Injective f :=
      fun h s₁ s₂ hf ↦ by_contra fun hs ↦ h s₁ s₂ ⟨0, hk⟩ hs (congrArg (fun φ ↦ φ ⟨0, hk⟩) hf)
    simp only [F, U, Finset.mem_filter, Finset.mem_univ, true_and,
      union_graphs_eq_univ_iff_disjoint hk f]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hinj_of_disj h, hinj_of_disj h, h⟩⟩
  rw [hfilter_eq, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card (α := {f : Fin n → (Fin k ↪ Fin n) //
      ∀ s₁ s₂ i, s₁ ≠ s₂ → f s₁ i ≠ f s₂ i}), rectCount_def]
  exact Nat.card_congr (rectEquivDisjointEmbeddings k n)

/-- **Shao–Wei Formula for Latin Squares**: for every `n : ℕ`, the number of Latin squares of
order `n` is
\[
  L(n) = n! \sum_{A \in \{0, 1\}^{n \times n}} (-1)^{\tau_0(A)} \binom{\mathrm{perm}(A)}{n}.
\] -/
theorem shaoWei_squareCount (n : ℕ) :
    (squareCount (Fin n) : ℤ) =
      (n.factorial : ℤ) * ∑ A : Matrix (Fin n) (Fin n) (Fin 2),
        (-1 : ℤ) ^ A.zeroEntryCount *
          (Nat.choose (A.map fun x ↦ (x : ℕ)).permanent n : ℤ) := by
  by_cases hn : n = 0
  · subst hn
    let _ : Unique (LatinSquare (Fin 0)) :=
      { default := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
        uniq := fun L ↦ by ext i; exact Fin.elim0 i }
    let _ : Unique (Matrix (Fin 0) (Fin 0) (Fin 2)) :=
      { default := Matrix.of fun i ↦ Fin.elim0 i
        uniq := fun A ↦ by ext i; exact Fin.elim0 i }
    simp [squareCount_def, Matrix.zeroEntryCount_def, Matrix.permanent_isEmpty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [← rectCount_self n, shaoWei_rectCount hn_pos]
    refine congrArg ((n.factorial : ℤ) * ·) (Finset.sum_congr rfl fun A _ ↦ ?_)
    rw [Matrix.rectPermanent_eq_permanent]

end ShaoWei

/-! ### Reduced Latin Squares and Small-Order Exact Counts -/

section ReducedAndSmallOrders

@[simp]
private lemma perm_one_apply {α : Type*} (x : α) : (1 : Equiv.Perm α) x = x := rfl

@[simp]
private lemma perm_one_symm_apply {α : Type*} (x : α) : (1 : Equiv.Perm α).symm x = x := rfl

/-- Factorization of order-`n` Latin squares (`n ≥ 1`) into a row-`0` permutation, a column-`0`
permutation on `Fin n \ {0}`, and a reduced Latin square at `0`. -/
noncomputable def equivPermProdReduced (n : ℕ) [NeZero n] :
    LatinSquare (Fin n) ≃
      Equiv.Perm (Fin n) × Equiv.Perm {x : Fin n // x ≠ 0} ×
        {R : LatinSquare (Fin n) // R.IsReducedAt 0} :=
  let extendPermZero (τ : Equiv.Perm {x : Fin n // x ≠ 0}) : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if h : i = 0 then 0 else (τ ⟨i, h⟩).val
      invFun := fun i ↦ if h : i = 0 then 0 else (τ.symm ⟨i, h⟩).val
      left_inv := fun i ↦ by
        by_cases h : i = 0
        · simp [h]
        · simp [h, (τ ⟨i, h⟩).property]
      right_inv := fun i ↦ by
        by_cases h : i = 0
        · simp [h]
        · simp [h, (τ.symm ⟨i, h⟩).property] }
  { toFun := fun L ↦
      let σC : Equiv.Perm (Fin n) := L.rowEquiv 0
      let L₁ : LatinSquare (Fin n) := L.isotopicMap 1 σC 1
      have hrow0_inv : ∀ x : Fin n, L 0 ((L.rowEquiv 0).symm x) = x :=
        fun x ↦ (L.rowEquiv 0).apply_symm_apply x
      have hcol0 : ∀ i : Fin n, i ≠ 0 → L₁ i 0 ≠ 0 := by
        intro i hi h0
        have h00 : L₁ 0 0 = 0 := by simp [L₁, σC, isotopicMap_apply, hrow0_inv]
        exact hi (L₁.col_bijective 0 |>.injective (h0.trans h00.symm))
      let f₀ : {x : Fin n // x ≠ 0} → {x : Fin n // x ≠ 0} :=
          fun x ↦ ⟨L₁ x.val 0, hcol0 x.val x.property⟩
      have hf₀ : Function.Injective f₀ := fun x y h ↦
        Subtype.ext (L₁.col_bijective 0 |>.injective (congrArg Subtype.val h))
      let τ : Equiv.Perm {x : Fin n // x ≠ 0} :=
        Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀)
      let R : LatinSquare (Fin n) := L₁.isotopicMap (extendPermZero τ) 1 1
      have hred : R.IsReducedAt 0 := by
        rw [isReducedAt_iff]
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · have h0 : (extendPermZero τ).symm 0 = 0 := by simp [extendPermZero]
          simp [R, isotopicMap_apply, h0, L₁, σC, hrow0_inv]
        · by_cases hi : i = 0
          · subst hi
            have h0 : (extendPermZero τ).symm 0 = 0 := by simp [extendPermZero]
            simp [R, isotopicMap_apply, h0, L₁, σC, hrow0_inv]
          · have hi' : (extendPermZero τ).symm i = (τ.symm ⟨i, hi⟩).val := by
              simp [extendPermZero, hi]
            simp only [R, isotopicMap_apply, perm_one_apply, perm_one_symm_apply, hi']
            exact congrArg Subtype.val (τ.apply_symm_apply ⟨i, hi⟩)
      ⟨σC, τ, ⟨R, hred⟩⟩
    invFun := fun p ↦
      (p.2.2.val.isotopicMap (extendPermZero p.2.1).symm 1 1).isotopicMap 1 p.1.symm 1
    left_inv := fun L ↦ LatinSquare.ext fun i j ↦ by
      simp only [isotopicMap_apply, perm_one_apply, perm_one_symm_apply, Equiv.symm_symm]
      rw [Equiv.symm_apply_apply, (L.rowEquiv 0).symm_apply_apply]
    right_inv := fun p ↦ by
      rcases p with ⟨σC, τ, ⟨R, hred⟩⟩
      have hrow0 : ∀ j, R 0 j = j := (isReducedAt_iff.mp hred).1
      have hcol0 : ∀ i, R i 0 = i := (isReducedAt_iff.mp hred).2
      let L₀ := (R.isotopicMap (extendPermZero τ).symm 1 1).isotopicMap 1 σC.symm 1
      have hσC : L₀.rowEquiv 0 = σC := by
        ext j
        have h0 : extendPermZero τ 0 = 0 := by simp [extendPermZero]
        simp [L₀, isotopicMap_apply, h0, hrow0]
      have hL1 : ∀ i j, (L₀.isotopicMap 1 (L₀.rowEquiv 0) 1) i j =
          R (extendPermZero τ i) j := by
        intro i j
        simp [L₀, hσC, isotopicMap_apply]
      have hcol_ne : ∀ i : Fin n, i ≠ 0 →
          (L₀.isotopicMap 1 (L₀.rowEquiv 0) 1) i 0 ≠ 0 := by
        intro i hi h0
        have h00 : (L₀.isotopicMap 1 (L₀.rowEquiv 0) 1) 0 0 = 0 := by
          have hz : extendPermZero τ 0 = 0 := by simp [extendPermZero]
          rw [hL1, hz, hcol0]
        exact hi ((L₀.isotopicMap 1 (L₀.rowEquiv 0) 1).col_bijective 0 |>.injective
          (h0.trans h00.symm))
      have hinj_col : Function.Injective (fun x : {x : Fin n // x ≠ 0} ↦
          (⟨(L₀.isotopicMap 1 (L₀.rowEquiv 0) 1) x.val 0, hcol_ne x.val x.property⟩ :
            {x : Fin n // x ≠ 0})) := fun x y h ↦ Subtype.ext
        ((L₀.isotopicMap 1 (L₀.rowEquiv 0) 1).col_bijective 0 |>.injective
          (congrArg Subtype.val h))
      have hτeq : Equiv.ofBijective (fun x : {x : Fin n // x ≠ 0} ↦
          (⟨(L₀.isotopicMap 1 (L₀.rowEquiv 0) 1) x.val 0, hcol_ne x.val x.property⟩ :
            {x : Fin n // x ≠ 0}))
          (Finite.injective_iff_bijective.mp hinj_col) = τ := by
        ext ⟨x, hx⟩
        have hx' : extendPermZero τ x = (τ ⟨x, hx⟩).val := by simp [extendPermZero, hx]
        simp only [Equiv.ofBijective_apply]
        rw [hL1, hx', hcol0]
      dsimp only
      refine Prod.ext hσC (Prod.ext ?_ ?_)
      · exact hτeq
      · refine Subtype.ext (LatinSquare.ext fun i j ↦ ?_)
        change ((L₀.isotopicMap 1 (L₀.rowEquiv 0) 1).isotopicMap (extendPermZero _) 1 1) i j =
          R i j
        rw [hτeq]
        change (L₀.isotopicMap 1 (L₀.rowEquiv 0) 1) ((extendPermZero τ).symm i) j = R i j
        rw [hL1, Equiv.apply_symm_apply] }

/-- For `n ≥ 1`, `L(n) = n! * (n - 1)! * R_n`, where `R_n` is the number of reduced order-`n`
Latin squares. -/
theorem squareCount_eq_factorial_mul_reduced (n : ℕ) [NeZero n] :
    squareCount (Fin n) =
      n.factorial * (n - 1).factorial * Nat.card {R : LatinSquare (Fin n) // R.IsReducedAt 0} := by
  have hcard : Nat.card {x : Fin n // x ≠ 0} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  rw [squareCount_def, Nat.card_congr (equivPermProdReduced n), Nat.card_prod, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, hcard,
    mul_assoc]

/-- `L(0) = 1`. -/
@[simp]
theorem squareCount_fin_zero : squareCount (Fin 0) = 1 := by
  let _ : Unique (LatinSquare (Fin 0)) :=
    { default := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
      uniq := fun L ↦ by ext i; exact Fin.elim0 i }
  exact Nat.card_unique

private lemma reduced_fin_one_card :
    Nat.card {R : LatinSquare (Fin 1) // R.IsReducedAt 0} = 1 := by
  let _ : Unique {R : LatinSquare (Fin 1) // R.IsReducedAt 0} :=
    { default := ⟨LatinSquare.add (Fin 1), isReducedAt_zero_add (A := Fin 1)⟩
      uniq := fun ⟨R, hR⟩ ↦ Subtype.ext (LatinSquare.ext fun i j ↦ by
        fin_cases i
        fin_cases j
        simp [(isReducedAt_iff.mp hR).1]) }
  exact Nat.card_unique

/-- `L(1) = 1`. -/
@[simp]
theorem squareCount_fin_one : squareCount (Fin 1) = 1 := by
  rw [squareCount_eq_factorial_mul_reduced 1, reduced_fin_one_card]
  norm_num

private lemma reduced_fin_two_card :
    Nat.card {R : LatinSquare (Fin 2) // R.IsReducedAt 0} = 1 := by
  let _ : Unique {R : LatinSquare (Fin 2) // R.IsReducedAt 0} :=
    { default := ⟨LatinSquare.add (Fin 2), isReducedAt_zero_add (A := Fin 2)⟩
      uniq := fun ⟨R, hR⟩ ↦ by
        obtain ⟨hr, hc⟩ := isReducedAt_iff.mp hR
        obtain ⟨v, hv⟩ : ∃ v, R 1 1 = v := ⟨R 1 1, rfl⟩
        fin_cases v
        · refine Subtype.ext (LatinSquare.ext fun i j ↦ ?_)
          fin_cases i <;> fin_cases j <;> simp [hr, hc, hv]
        · exact absurd ((R.row_bijective 1).injective (hv.trans (hc 1).symm)) (by decide) }
  exact Nat.card_unique

/-- `L(2) = 2`. -/
@[simp]
theorem squareCount_fin_two : squareCount (Fin 2) = 2 := by
  rw [squareCount_eq_factorial_mul_reduced 2, reduced_fin_two_card]
  norm_num

private lemma fin3_eq_of_ne_two (a b c : Fin 3) {x : Fin 3}
    (hcover : ∀ y : Fin 3, y = a ∨ y = b ∨ y = c)
    (ha : x ≠ a) (hb : x ≠ b) : x = c := by
  rcases hcover x with rfl | rfl | rfl
  · exact absurd rfl ha
  · exact absurd rfl hb
  · rfl

private lemma reduced_fin_three_card :
    Nat.card {R : LatinSquare (Fin 3) // R.IsReducedAt 0} = 1 := by
  let _ : Unique {R : LatinSquare (Fin 3) // R.IsReducedAt 0} :=
    { default := ⟨LatinSquare.add (Fin 3), isReducedAt_zero_add (A := Fin 3)⟩
      uniq := fun ⟨R, hR⟩ ↦ by
        obtain ⟨hr, hc⟩ := isReducedAt_iff.mp hR
        have hinjR := fun i ↦ (R.row_bijective i).injective
        have hinjC := fun j ↦ (R.col_bijective j).injective
        have h11 : R 1 1 = 2 := fin3_eq_of_ne_two 0 1 2 (by decide)
          (fun h ↦ by
            have h12 : R 1 2 = 2 := fin3_eq_of_ne_two 0 1 2 (by decide)
              (fun h' ↦ absurd (hinjR 1 (h'.trans h.symm)) (by decide))
              (fun h' ↦ absurd (hinjR 1 (h'.trans (hc 1).symm)) (by decide))
            exact absurd (hinjC 2 (h12.trans (hr 2).symm)) (by decide))
          (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
        have h12 : R 1 2 = 0 := fin3_eq_of_ne_two 1 2 0 (by decide)
          (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
          (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
        have h21 : R 2 1 = 0 := fin3_eq_of_ne_two 1 2 0 (by decide)
          (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
          (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
        have h22 : R 2 2 = 1 := fin3_eq_of_ne_two 0 2 1 (by decide)
          (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
          (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
        refine Subtype.ext (LatinSquare.ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> simp [hr, hc, h11, h12, h21, h22] }
  exact Nat.card_unique

/-- `L(3) = 12`. -/
@[simp]
theorem squareCount_fin_three : squareCount (Fin 3) = 12 := by
  rw [squareCount_eq_factorial_mul_reduced 3, reduced_fin_three_card]
  norm_num

private def mkFin4Square (f : Fin 4 → Fin 4 → Fin 4)
    (hrow : ∀ i : Fin 4, ∀ j₁ j₂ : Fin 4, f i j₁ = f i j₂ → j₁ = j₂)
    (hcol : ∀ j : Fin 4, ∀ i₁ i₂ : Fin 4, f i₁ j = f i₂ j → i₁ = i₂) :
    LatinSquare (Fin 4) where
  toFun := f
  row_bijective i := Finite.injective_iff_bijective.mp (hrow i)
  col_bijective j := Finite.injective_iff_bijective.mp (hcol j)

private def red4Tables : Fin 4 → Fin 4 → Fin 4 → Fin 4
  | 0 => ![ ![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0] ]
  | 1 => ![ ![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1] ]
  | 2 => ![ ![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2] ]
  | 3 => ![ ![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0] ]

private lemma red4Tables_isReduced (k : Fin 4) :
    ∃ R : LatinSquare (Fin 4), R.IsReducedAt 0 ∧ R.toFun = red4Tables k := by
  fin_cases k
  · refine ⟨mkFin4Square (red4Tables 0) (by decide) (by decide),
      (isReducedAt_iff).mpr ⟨by decide, by decide⟩, rfl⟩
  · refine ⟨mkFin4Square (red4Tables 1) (by decide) (by decide),
      (isReducedAt_iff).mpr ⟨by decide, by decide⟩, rfl⟩
  · refine ⟨mkFin4Square (red4Tables 2) (by decide) (by decide),
      (isReducedAt_iff).mpr ⟨by decide, by decide⟩, rfl⟩
  · refine ⟨mkFin4Square (red4Tables 3) (by decide) (by decide),
      (isReducedAt_iff).mpr ⟨by decide, by decide⟩, rfl⟩

private lemma fin4_eq_of_ne_three (a b c d : Fin 4) {x : Fin 4}
    (hcover : ∀ y : Fin 4, y = a ∨ y = b ∨ y = c ∨ y = d)
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : x = d := by
  rcases hcover x with rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · exact absurd rfl hb
  · exact absurd rfl hc
  · rfl

private lemma reduced_fin_four_classify (R : LatinSquare (Fin 4)) (hR : R.IsReducedAt 0) :
    ∃ k : Fin 4, R.toFun = red4Tables k := by
  obtain ⟨hr, hc⟩ := isReducedAt_iff.mp hR
  have hinjR := fun i ↦ (R.row_bijective i).injective
  have hinjC := fun j ↦ (R.col_bijective j).injective
  obtain ⟨v11, h11⟩ : ∃ v, R 1 1 = v := ⟨R 1 1, rfl⟩
  fin_cases v11
  · have h12 : R 1 2 = 3 := fin4_eq_of_ne_three 0 1 2 3 (by decide)
      (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
      (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
    have h13 : R 1 3 = 2 := fin4_eq_of_ne_three 0 1 3 2 (by decide)
      (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans h12.symm)) (by decide))
    have h21 : R 2 1 = 3 := fin4_eq_of_ne_three 0 1 2 3 (by decide)
      (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
      (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
    have h31 : R 3 1 = 2 := fin4_eq_of_ne_three 0 1 3 2 (by decide)
      (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans h21.symm)) (by decide))
    obtain ⟨v22, h22⟩ : ∃ v, R 2 2 = v := ⟨R 2 2, rfl⟩
    fin_cases v22
    · have h23 : R 2 3 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
        (fun h ↦ absurd (hinjR 2 (h.trans h22.symm)) (by decide))
        (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
        (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
      have h32 : R 3 2 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
        (fun h ↦ absurd (hinjC 2 (h.trans h22.symm)) (by decide))
        (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
        (fun h ↦ absurd (hinjC 2 (h.trans h12.symm)) (by decide))
      have h33 : R 3 3 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
        (fun h ↦ absurd (hinjR 3 (h.trans h32.symm)) (by decide))
        (fun h ↦ absurd (hinjR 3 (h.trans h31.symm)) (by decide))
        (fun h ↦ absurd (hinjR 3 (h.trans (hc 3).symm)) (by decide))
      refine ⟨0, funext fun i ↦ funext fun j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [hr, hc, h11, h12, h13, h21, h22, h23, h31, h32, h33, red4Tables]
    · have h23 : R 2 3 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
        (fun h ↦ absurd (hinjR 2 (h.trans h22.symm)) (by decide))
        (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
        (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
      have h32 : R 3 2 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
        (fun h ↦ absurd (hinjC 2 (h.trans h22.symm)) (by decide))
        (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
        (fun h ↦ absurd (hinjC 2 (h.trans h12.symm)) (by decide))
      have h33 : R 3 3 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
        (fun h ↦ absurd (hinjR 3 (h.trans h32.symm)) (by decide))
        (fun h ↦ absurd (hinjR 3 (h.trans h31.symm)) (by decide))
        (fun h ↦ absurd (hinjR 3 (h.trans (hc 3).symm)) (by decide))
      refine ⟨1, funext fun i ↦ funext fun j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [hr, hc, h11, h12, h13, h21, h22, h23, h31, h32, h33, red4Tables]
    · exact absurd (hinjR 2 (h22.trans (hc 2).symm)) (by decide)
    · exact absurd (hinjR 2 (h22.trans h21.symm)) (by decide)
  · exact absurd (hinjR 1 (h11.trans (hc 1).symm)) (by decide)
  · have h13 : R 1 3 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
      (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
      (fun h ↦ absurd (hinjC 3 (h.trans (hr 3).symm)) (by decide))
    have h12 : R 1 2 = 3 := fin4_eq_of_ne_three 0 1 2 3 (by decide)
      (fun h ↦ absurd (hinjR 1 (h.trans h13.symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
    have h31 : R 3 1 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
      (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
      (fun h ↦ absurd (hinjR 3 (h.trans (hc 3).symm)) (by decide))
    have h21 : R 2 1 = 3 := fin4_eq_of_ne_three 0 1 2 3 (by decide)
      (fun h ↦ absurd (hinjC 1 (h.trans h31.symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
    have h22 : R 2 2 = 0 := by
      obtain ⟨v22, h22⟩ : ∃ v, R 2 2 = v := ⟨R 2 2, rfl⟩
      fin_cases v22
      · exact h22
      · have h23 : R 2 3 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
          (fun h ↦ absurd (hinjR 2 (h.trans h22.symm)) (by decide))
          (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
          (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
        exact absurd (hinjC 3 (h23.trans h13.symm)) (by decide)
      · exact absurd (hinjR 2 (h22.trans (hc 2).symm)) (by decide)
      · exact absurd (hinjR 2 (h22.trans h21.symm)) (by decide)
    have h23 : R 2 3 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
      (fun h ↦ absurd (hinjR 2 (h.trans h22.symm)) (by decide))
      (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
      (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
    have h32 : R 3 2 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
      (fun h ↦ absurd (hinjR 3 (h.trans h31.symm)) (by decide))
      (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
      (fun h ↦ absurd (hinjR 3 (h.trans (hc 3).symm)) (by decide))
    have h33 : R 3 3 = 2 := fin4_eq_of_ne_three 0 1 3 2 (by decide)
      (fun h ↦ absurd (hinjR 3 (h.trans h31.symm)) (by decide))
      (fun h ↦ absurd (hinjR 3 (h.trans h32.symm)) (by decide))
      (fun h ↦ absurd (hinjR 3 (h.trans (hc 3).symm)) (by decide))
    refine ⟨2, funext fun i ↦ funext fun j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [hr, hc, h11, h12, h13, h21, h22, h23, h31, h32, h33, red4Tables]
  · have h12 : R 1 2 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
      (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
      (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
    have h13 : R 1 3 = 2 := fin4_eq_of_ne_three 0 1 3 2 (by decide)
      (fun h ↦ absurd (hinjR 1 (h.trans h12.symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans (hc 1).symm)) (by decide))
      (fun h ↦ absurd (hinjR 1 (h.trans h11.symm)) (by decide))
    have h21 : R 2 1 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
      (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
      (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
    have h31 : R 3 1 = 2 := fin4_eq_of_ne_three 0 1 3 2 (by decide)
      (fun h ↦ absurd (hinjC 1 (h.trans h21.symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans (hr 1).symm)) (by decide))
      (fun h ↦ absurd (hinjC 1 (h.trans h11.symm)) (by decide))
    have h22 : R 2 2 = 3 := by
      obtain ⟨v22, h22⟩ : ∃ v, R 2 2 = v := ⟨R 2 2, rfl⟩
      fin_cases v22
      · exact absurd (hinjR 2 (h22.trans h21.symm)) (by decide)
      · have h23 : R 2 3 = 3 := fin4_eq_of_ne_three 0 1 2 3 (by decide)
          (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
          (fun h ↦ absurd (hinjR 2 (h.trans h22.symm)) (by decide))
          (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
        have h32 : R 3 2 = 3 := fin4_eq_of_ne_three 0 1 2 3 (by decide)
          (fun h ↦ absurd (hinjC 2 (h.trans h12.symm)) (by decide))
          (fun h ↦ absurd (hinjC 2 (h.trans h22.symm)) (by decide))
          (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
        exact absurd (hinjR 3 (h32.trans (hc 3).symm)) (by decide)
      · exact absurd (hinjR 2 (h22.trans (hc 2).symm)) (by decide)
      · exact h22
    have h23 : R 2 3 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
      (fun h ↦ absurd (hinjR 2 (h.trans h21.symm)) (by decide))
      (fun h ↦ absurd (hinjR 2 (h.trans (hc 2).symm)) (by decide))
      (fun h ↦ absurd (hinjR 2 (h.trans h22.symm)) (by decide))
    have h32 : R 3 2 = 1 := fin4_eq_of_ne_three 0 2 3 1 (by decide)
      (fun h ↦ absurd (hinjC 2 (h.trans h12.symm)) (by decide))
      (fun h ↦ absurd (hinjC 2 (h.trans (hr 2).symm)) (by decide))
      (fun h ↦ absurd (hinjC 2 (h.trans h22.symm)) (by decide))
    have h33 : R 3 3 = 0 := fin4_eq_of_ne_three 1 2 3 0 (by decide)
      (fun h ↦ absurd (hinjR 3 (h.trans h32.symm)) (by decide))
      (fun h ↦ absurd (hinjR 3 (h.trans h31.symm)) (by decide))
      (fun h ↦ absurd (hinjR 3 (h.trans (hc 3).symm)) (by decide))
    refine ⟨3, funext fun i ↦ funext fun j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [hr, hc, h11, h12, h13, h21, h22, h23, h31, h32, h33, red4Tables]

private lemma reduced_fin_four_card :
    Nat.card {R : LatinSquare (Fin 4) // R.IsReducedAt 0} = 4 := by
  classical
  let f : Fin 4 → {R : LatinSquare (Fin 4) // R.IsReducedAt 0} := fun k ↦
    ⟨Classical.choose (red4Tables_isReduced k), (Classical.choose_spec (red4Tables_isReduced k)).1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
    · have htbl : red4Tables k₁ = red4Tables k₂ := by
        rw [← (Classical.choose_spec (red4Tables_isReduced k₁)).2,
          ← (Classical.choose_spec (red4Tables_isReduced k₂)).2]
        exact congrArg (fun x ↦ x.val.toFun) h
      fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd htbl (by decide)
    · obtain ⟨k, hk⟩ := reduced_fin_four_classify R hR
      refine ⟨k, Subtype.ext (LatinSquare.ext fun i j ↦ ?_)⟩
      have hspec := congrFun (congrFun (Classical.choose_spec (red4Tables_isReduced k)).2 i) j
      exact hspec.trans (congrFun (congrFun hk i) j).symm
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm.trans (Nat.card_fin 4)

/-- `L(4) = 576`. -/
@[simp]
theorem squareCount_fin_four : squareCount (Fin 4) = 576 := by
  rw [squareCount_eq_factorial_mul_reduced 4, reduced_fin_four_card]
  norm_num

end ReducedAndSmallOrders

/-! ### Row-by-Row Extension Recurrence and Dénes–Keedwell / Brégman–Minc Bounds -/

section PermanentBounds

/-- Availability matrix of a `k × n` Latin rectangle `R`: entry `(s, j)` is `1` if symbol `s`
does not occur in column `j` of `R`, and `0` otherwise. -/
def availMatrix {k n : ℕ} (R : Fin k → Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s j ↦ if ∀ i : Fin k, R i j ≠ s then 1 else 0

@[simp]
theorem availMatrix_apply {k n : ℕ} (R : Fin k → Fin n → Fin n) (s j : Fin n) :
    availMatrix R s j = if ∀ i : Fin k, R i j ≠ s then 1 else 0 :=
  rfl

theorem availMatrix_nonneg {k n : ℕ} (R : Fin k → Fin n → Fin n) (s j : Fin n) :
    0 ≤ availMatrix R s j := by
  simp only [availMatrix_apply]
  split_ifs <;> norm_num

/-- Every column of `availMatrix R` for a `k × n` Latin rectangle (`k ≤ n`) sums to `n - k`. -/
theorem sum_col_availMatrix {k n : ℕ} {R : Fin k → Fin n → Fin n}
    (hR : IsLatinRectangle R) (hkn : k ≤ n) (j : Fin n) :
    ∑ s : Fin n, availMatrix R s j = (n - k : ℝ) := by
  classical
  let used : Finset (Fin n) := Finset.univ.image fun i : Fin k ↦ R i j
  have hused_card : used.card = k := by
    rw [Finset.card_image_of_injective _ (hR.2 j), Finset.card_fin]
  have hfilter_eq : (Finset.univ.filter fun s : Fin n ↦ ∀ i : Fin k, R i j ≠ s) = usedᶜ := by
    ext s
    simp [used]
  have hsum : (∑ s : Fin n, availMatrix R s j) =
      ((Finset.univ.filter fun s : Fin n ↦ ∀ i : Fin k, R i j ≠ s).card : ℝ) := by
    rw [Finset.card_filter]
    simp [availMatrix_apply]
  rw [hsum, hfilter_eq, Finset.card_compl, Fintype.card_fin, hused_card, Nat.cast_sub hkn]

/-- Every row of `availMatrix R` for a `k × n` Latin rectangle (`k ≤ n`) sums to `n - k`. -/
theorem sum_row_availMatrix {k n : ℕ} {R : Fin k → Fin n → Fin n}
    (hR : IsLatinRectangle R) (hkn : k ≤ n) (s : Fin n) :
    ∑ j : Fin n, availMatrix R s j = (n - k : ℝ) := by
  classical
  let colOf : Fin k → Fin n := fun i ↦
    (Equiv.ofBijective (R i) (Finite.injective_iff_bijective.mp (hR.1 i))).symm s
  have hcolOf_inj : Function.Injective colOf := fun i₁ i₂ h ↦ by
    set e₁ := Equiv.ofBijective (R i₁) (Finite.injective_iff_bijective.mp (hR.1 i₁))
    set e₂ := Equiv.ofBijective (R i₂) (Finite.injective_iff_bijective.mp (hR.1 i₂))
    have h1 : R i₁ (e₁.symm s) = s := e₁.apply_symm_apply s
    have h2 : R i₂ (e₂.symm s) = s := e₂.apply_symm_apply s
    dsimp only [colOf] at h
    rw [h] at h1
    exact hR.2 (e₂.symm s) (h1.trans h2.symm)
  have hmem_image : ∀ j : Fin n, j ∈ Finset.univ.image colOf ↔ ∃ i : Fin k, R i j = s := by
    intro j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, colOf]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (Equiv.ofBijective (R i) _).apply_symm_apply s⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (Equiv.ofBijective (R i) _).symm_apply_apply j⟩
  have hfilter_eq : (Finset.univ.filter fun j : Fin n ↦ ∀ i : Fin k, R i j ≠ s) =
      (Finset.univ.image colOf)ᶜ := by
    ext j
    rw [Finset.mem_filter, Finset.mem_compl, hmem_image j]
    simp
  have hsum : (∑ j : Fin n, availMatrix R s j) =
      ((Finset.univ.filter fun j : Fin n ↦ ∀ i : Fin k, R i j ≠ s).card : ℝ) := by
    rw [Finset.card_filter]
    simp [availMatrix_apply]
  rw [hsum, hfilter_eq, Finset.card_compl, Fintype.card_fin,
    Finset.card_image_of_injective _ hcolOf_inj, Finset.card_fin, Nat.cast_sub hkn]

private lemma colSupportCard_availMatrix {k n : ℕ} {R : Fin k → Fin n → Fin n}
    (hR : IsLatinRectangle R) (hkn : k ≤ n) (j : Fin n) :
    (availMatrix R).colSupportCard j = n - k := by
  classical
  rw [Matrix.colSupportCard_eq_card_filter]
  have hfilter : (Finset.univ.filter fun s : Fin n ↦ availMatrix R s j ≠ 0) =
      Finset.univ.filter fun s : Fin n ↦ ∀ i : Fin k, R i j ≠ s := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, availMatrix_apply]
    by_cases h : ∀ i : Fin k, R i j ≠ s <;> simp [h]
  rw [hfilter]
  have hcast : ((Finset.univ.filter fun s : Fin n ↦ ∀ i : Fin k, R i j ≠ s).card : ℝ) =
      ((n - k : ℕ) : ℝ) := by
    have hsum : (∑ s : Fin n, availMatrix R s j) =
        ((Finset.univ.filter fun s : Fin n ↦ ∀ i : Fin k, R i j ≠ s).card : ℝ) := by
      rw [Finset.card_filter]
      simp [availMatrix_apply]
    rw [← hsum, sum_col_availMatrix hR hkn j, Nat.cast_sub hkn]
  exact Nat.cast_injective hcast

private lemma permanent_availMatrix_eq_card {k n : ℕ} (R : Fin k → Fin n → Fin n) :
    (availMatrix R).permanent =
      (Nat.card {σ : Equiv.Perm (Fin n) // ∀ (i : Fin k) (j : Fin n), R i j ≠ σ j} : ℝ) := by
  classical
  rw [Matrix.permanent, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : ∀ (i : Fin k) (j : Fin n), R i j ≠ σ j
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.cast_zero]
    push Not at h
    rcases h with ⟨i₀, j₀, hij⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp only [availMatrix_apply]
    exact ite_eq_right_iff.mpr fun hfor ↦ absurd hij (hfor i₀)

private noncomputable def rectSuccEquiv (k n : ℕ) :
    {R : Fin (k + 1) → Fin n → Fin n // IsLatinRectangle R} ≃
      Σ R : {R : Fin k → Fin n → Fin n // IsLatinRectangle R},
        {σ : Equiv.Perm (Fin n) // ∀ (i : Fin k) (j : Fin n), R.val i j ≠ σ j} where
  toFun R :=
    ⟨⟨Fin.init R.val, R.property.comp_injective (Fin.castSucc_injective (n := k))⟩,
     ⟨Equiv.ofBijective (R.val (Fin.last k))
        (Finite.injective_iff_bijective.mp (R.property.1 (Fin.last k))),
      fun i j h ↦ (Fin.castSucc_ne_last i) (R.property.2 j h)⟩⟩
  invFun p :=
    ⟨Fin.snoc p.1.val p.2.val,
     ⟨fun i ↦ by
        induction i using Fin.lastCases with
        | last =>
          intro j₁ j₂ h
          simp only [Fin.snoc_last] at h
          exact p.2.val.injective h
        | cast i₀ =>
          intro j₁ j₂ h
          simp only [Fin.snoc_castSucc] at h
          exact p.1.property.1 i₀ h,
      fun j i₁ i₂ h ↦ by
        induction i₁ using Fin.lastCases with
        | last =>
          induction i₂ using Fin.lastCases with
          | last => rfl
          | cast i₂ =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd h.symm (p.2.property i₂ j)
        | cast i₁ =>
          induction i₂ using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd h (p.2.property i₁ j)
          | cast i₂ =>
            simp only [Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (p.1.property.2 j h)⟩⟩
  left_inv R := by
    ext i j
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.init]
  right_inv p := by
    rcases p with ⟨⟨R, hR⟩, ⟨σ, hσ⟩⟩
    dsimp only
    refine Sigma.ext (Subtype.ext (funext fun i ↦ funext fun j ↦ by simp)) ?_
    refine (Subtype.heq_iff_coe_eq fun σ' ↦ ?_).mpr (Equiv.ext fun j ↦ by simp)
    simp

private lemma rectCount_succ_eq_sum_permanent (k n : ℕ)
    [Fintype {R : Fin k → Fin n → Fin n // IsLatinRectangle R}] :
    (rectCount (k + 1) n : ℝ) =
      ∑ R : {R : Fin k → Fin n → Fin n // IsLatinRectangle R}, (availMatrix R.val).permanent := by
  classical
  have hcard : rectCount (k + 1) n =
      ∑ R : {R : Fin k → Fin n → Fin n // IsLatinRectangle R},
        Nat.card {σ : Equiv.Perm (Fin n) // ∀ (i : Fin k) (j : Fin n), R.val i j ≠ σ j} := by
    rw [rectCount_def, Nat.card_congr (rectSuccEquiv k n), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  rw [hcard, Nat.cast_sum]
  exact Finset.sum_congr rfl fun R _ ↦ (permanent_availMatrix_eq_card R.val).symm

/-- Row-by-row Dénes–Keedwell / van der Waerden lower recurrence for Latin rectangles:
for `k < n`, `L((k + 1) × n) ≥ (n! * (n - k)^n / n^n) * L(k × n)`. -/
theorem rectCount_succ_lower {k n : ℕ} (hkn : k < n) :
    ((n.factorial : ℝ) * ((n - k : ℝ) ^ n) / (n : ℝ) ^ n) * (rectCount k n : ℝ) ≤
      (rectCount (k + 1) n : ℝ) := by
  classical
  have instF : Fintype {R : Fin k → Fin n → Fin n // IsLatinRectangle R} := Fintype.ofFinite _
  have hd_pos : (0 : ℝ) < (n - k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hd_ne : (n - k : ℝ) ≠ 0 := hd_pos.ne'
  rw [@rectCount_succ_eq_sum_permanent k n instF, rectCount_def,
    @Nat.card_eq_fintype_card _ instF]
  have hconst : (∑ _R : {R : Fin k → Fin n → Fin n // IsLatinRectangle R},
      ((n.factorial : ℝ) * ((n - k : ℝ) ^ n) / (n : ℝ) ^ n)) =
      ((n.factorial : ℝ) * ((n - k : ℝ) ^ n) / (n : ℝ) ^ n) *
        (Fintype.card {R : Fin k → Fin n → Fin n // IsLatinRectangle R} : ℝ) := by
    simp [mul_comm]
  rw [← hconst]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  let D : Matrix (Fin n) (Fin n) ℝ := (n - k : ℝ)⁻¹ • availMatrix R.val
  have hD_mem : D ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hd_pos.le) (availMatrix_nonneg R.val i j),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [D, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        sum_row_availMatrix R.property hkn.le i, inv_mul_cancel₀ hd_ne]
    · simp only [D, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        sum_col_availMatrix R.property hkn.le j, inv_mul_cancel₀ hd_ne]
  have hvdw := Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic hD_mem
  rw [Matrix.permanent_smul, Fintype.card_fin, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (pow_pos hd_pos n), div_mul_eq_mul_div] at hvdw
  simpa [Fintype.card_fin] using hvdw

/-- Row-by-row Brégman–Minc upper recurrence for Latin rectangles:
for `k < n`, `L((k + 1) × n) ≤ bregmanWeight (n - k)^n * L(k × n)`. -/
theorem rectCount_succ_upper {k n : ℕ} (hkn : k < n) :
    (rectCount (k + 1) n : ℝ) ≤ (Real.bregmanWeight (n - k)) ^ n * (rectCount k n : ℝ) := by
  classical
  have instF : Fintype {R : Fin k → Fin n → Fin n // IsLatinRectangle R} := Fintype.ofFinite _
  rw [@rectCount_succ_eq_sum_permanent k n instF, rectCount_def,
    @Nat.card_eq_fintype_card _ instF]
  have hconst : (∑ _R : {R : Fin k → Fin n → Fin n // IsLatinRectangle R},
      (Real.bregmanWeight (n - k)) ^ n) =
      (Real.bregmanWeight (n - k)) ^ n *
        (Fintype.card {R : Fin k → Fin n → Fin n // IsLatinRectangle R} : ℝ) := by
    simp [mul_comm]
  rw [← hconst]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  have hbreg := Matrix.permanent_le_prod_bregmanWeight_colSupportCard (M := availMatrix R.val)
    fun s j ↦ by
      simp only [availMatrix_apply]
      split_ifs <;> norm_num
  have hprod : (∏ j : Fin n, Real.bregmanWeight ((availMatrix R.val).colSupportCard j)) =
      (Real.bregmanWeight (n - k)) ^ n := by
    simp [colSupportCard_availMatrix R.property hkn.le]
  exact hbreg.trans_eq hprod

/-- **Dénes–Keedwell Lower Bound** in cleared-denominator natural-number form:
`(n!)^{2n} ≤ L(n) * n^{n^2}` for all `n : ℕ`. -/
theorem pow_two_mul_factorial_le_squareCount_mul_pow (n : ℕ) :
    (n.factorial) ^ (2 * n) ≤ squareCount (Fin n) * n ^ (n ^ 2) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrec : ∀ k : ℕ, k ≤ n →
      ((n.factorial : ℝ) ^ k * (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)) ^ n) /
        ((n : ℝ) ^ (k * n)) ≤ (rectCount k n : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < n := hk
      have ih' := ih hk_lt.le
      have hstep := rectCount_succ_lower hk_lt
      have hsub_nonneg : (0 : ℝ) ≤ (n - k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le)
      have hfac_nonneg : 0 ≤ (n.factorial : ℝ) * ((n - k : ℝ) ^ n) / (n : ℝ) ^ n := by positivity
      calc ((n.factorial : ℝ) ^ (k + 1) *
              (∏ i ∈ Finset.range (k + 1), ((n - i : ℕ) : ℝ)) ^ n) /
            ((n : ℝ) ^ ((k + 1) * n))
          = ((n.factorial : ℝ) * ((n - k : ℝ) ^ n) / (n : ℝ) ^ n) *
              (((n.factorial : ℝ) ^ k * (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)) ^ n) /
                ((n : ℝ) ^ (k * n))) := by
            rw [Finset.prod_range_succ, Nat.cast_sub hk_lt.le, mul_pow, pow_succ,
              show (k + 1) * n = n + k * n by ring, pow_add]
            ring
        _ ≤ ((n.factorial : ℝ) * ((n - k : ℝ) ^ n) / (n : ℝ) ^ n) * (rectCount k n : ℝ) :=
            mul_le_mul_of_nonneg_left ih' hfac_nonneg
        _ ≤ (rectCount (k + 1) n : ℝ) := hstep
  have hfull := hrec n le_rfl
  rw [rectCount_self] at hfull
  have hprod_fact : (∏ i ∈ Finset.range n, ((n - i : ℕ) : ℝ)) = (n.factorial : ℝ) := by
    have hnat : (∏ i ∈ Finset.range n, (n - i)) = n.factorial := by
      have href : (∏ i ∈ Finset.range n, (n - i)) = ∏ i ∈ Finset.range n, (i + 1) := by
        rw [← Finset.prod_range_reflect (fun i ↦ i + 1) n]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have := Finset.mem_range.mp hx
        omega
      exact href.trans (Finset.prod_range_add_one_eq_factorial n)
    exact_mod_cast hnat
  rw [hprod_fact, ← pow_add, ← two_mul, show n * n = n ^ 2 by ring,
    div_le_iff₀ (pow_pos hn_real_pos (n ^ 2))] at hfull
  exact_mod_cast hfull

/-- **Dénes–Keedwell Lower Bound**: for all `n ≥ 1`,
\[
  \frac{(n!)^{2n}}{n^{n^2}} \le L(n).
\] -/
theorem denesKeedwell_lower_bound {n : ℕ} (hn : 0 < n) :
    ((n.factorial : ℝ) ^ (2 * n)) / (n : ℝ) ^ (n ^ 2) ≤ (squareCount (Fin n) : ℝ) := by
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) (n ^ 2))]
  exact_mod_cast pow_two_mul_factorial_le_squareCount_mul_pow n

/-- Rational Dénes–Keedwell lower-bound function `D(n) = (n!)^{2n} / n^{n^2}`. -/
def denesKeedwellLower (n : ℕ) : ℚ :=
  ((n.factorial : ℚ) ^ (2 * n)) / ((n : ℚ) ^ (n ^ 2))

lemma denesKeedwellLower_def (n : ℕ) :
    denesKeedwellLower n = ((n.factorial : ℚ) ^ (2 * n)) / ((n : ℚ) ^ (n ^ 2)) :=
  rfl

private lemma two_pow_le_factorial_succ (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma one_add_inv_pow_le_three (n : ℕ) (hn : 0 < n) :
    ((n : ℚ)⁻¹ + 1) ^ n ≤ 3 := by
  rw [add_pow]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n : ℚ)⁻¹) ^ k * (1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) ≤
        1 / ((k.factorial : ℕ) : ℚ) := by
    intro k hk
    rw [one_pow, mul_one, inv_pow, inv_mul_eq_div]
    have hdesc : Nat.choose n k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hdesc_q : (Nat.choose n k : ℚ) * (k.factorial : ℚ) ≤ (n : ℚ) ^ k := by exact_mod_cast hdesc
    have hnk_pos : (0 : ℚ) < (n : ℚ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
    have hkf_pos : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_div_iff₀ hnk_pos hkf_pos, one_mul]
    exact hdesc_q
  calc ∑ k ∈ Finset.range (n + 1), ((n : ℚ)⁻¹) ^ k * (1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)
      ≤ ∑ k ∈ Finset.range (n + 1), (1 / ((k.factorial : ℕ) : ℚ)) := Finset.sum_le_sum hterm
    _ = 1 + ∑ k ∈ Finset.range n, (1 / (((k + 1).factorial : ℕ) : ℚ)) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
    _ ≤ 1 + ∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [one_div_pow, one_div_le_one_div (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))
          (by positivity)]
        exact_mod_cast two_pow_le_factorial_succ k
    _ ≤ 1 + 2 := by
        refine add_le_add le_rfl ?_
        have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k) =
            2 - 2 * (1 / 2 : ℚ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        rw [hgeom n]
        have : (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ n := by positivity
        linarith
    _ = 3 := by norm_num

/-- Monotonicity of the rational Dénes–Keedwell lower bound `denesKeedwellLower`. -/
theorem denesKeedwellLower_mono : Monotone denesKeedwellLower := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | _ | _ | n
  · simp [denesKeedwellLower_def]
  · simp [denesKeedwellLower_def]
  · simp [denesKeedwellLower_def]; norm_num
  change denesKeedwellLower (n + 3) ≤ denesKeedwellLower (n + 4)
  have hn_pos : 0 < n + 3 := Nat.succ_pos _
  have hn1_pos : 0 < n + 4 := Nat.succ_pos _
  have hthree : (3 : ℚ) ^ (n + 3) ≤ (((n + 3).factorial : ℚ)) ^ 2 := by
    have hnat : ∀ m : ℕ, 3 ≤ m → 3 ^ m ≤ (m.factorial) ^ 2 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (by omega : 3 ≤ k + 1) with hk | hk
        · rw [← hk]; norm_num [Nat.factorial]
        · have ih' := ih (by omega)
          rw [pow_succ', Nat.factorial_succ, mul_pow]
          have hk_sq : 3 ≤ (k + 1) ^ 2 := by nlinarith
          exact Nat.mul_le_mul hk_sq ih'
    exact_mod_cast hnat (n + 3) (by omega)
  have hpow_step : ((((n + 4 : ℕ) : ℚ)) / (((n + 3 : ℕ) : ℚ))) ^ ((n + 3) ^ 2) ≤
      (((n + 4 : ℕ) : ℚ)) * (((n + 3).factorial : ℚ)) ^ 2 := by
    have hdiv : (((n + 4 : ℕ) : ℚ)) / (((n + 3 : ℕ) : ℚ)) = (((n + 3 : ℕ) : ℚ))⁻¹ + 1 := by
      have hne : (((n + 3 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hne]
      push_cast
      ring
    rw [hdiv, sq, pow_mul]
    calc (((((n + 3 : ℕ) : ℚ))⁻¹ + 1) ^ (n + 3)) ^ (n + 3)
        ≤ (3 : ℚ) ^ (n + 3) :=
            pow_le_pow_left₀ (by positivity) (one_add_inv_pow_le_three (n + 3) hn_pos) (n + 3)
      _ ≤ (((n + 3).factorial : ℚ)) ^ 2 := hthree
      _ ≤ (((n + 4 : ℕ) : ℚ)) * (((n + 3).factorial : ℚ)) ^ 2 :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn1_pos)
  rw [denesKeedwellLower_def, denesKeedwellLower_def]
  have hn_q_pos : (0 : ℚ) < (((n + 3 : ℕ) : ℚ)) := Nat.cast_pos.mpr hn_pos
  have hn1_q_pos : (0 : ℚ) < (((n + 4 : ℕ) : ℚ)) := Nat.cast_pos.mpr hn1_pos
  rw [div_le_div_iff₀ (pow_pos hn_q_pos _) (pow_pos hn1_q_pos _)]
  have hexp : (n + 4) ^ 2 = (n + 3) ^ 2 + (2 * (n + 3) + 1) := by ring
  rw [hexp, pow_add, ← mul_assoc]
  have hfac_succ : (((n + 4).factorial : ℚ)) ^ (2 * (n + 4)) =
      (((n + 3).factorial : ℚ)) ^ (2 * (n + 3)) * ((((n + 4 : ℕ) : ℚ)) ^ (2 * (n + 3) + 1)) *
        ((((n + 4 : ℕ) : ℚ)) * (((n + 3).factorial : ℚ)) ^ 2) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, show 2 * (n + 4) = 2 * (n + 3) + 2 by ring,
      pow_add, pow_add]
    ring
  rw [hfac_succ]
  rw [div_pow, div_le_iff₀ (pow_pos hn_q_pos ((n + 3) ^ 2))] at hpow_step
  calc (((n + 3).factorial : ℚ)) ^ (2 * (n + 3)) *
          (((n + 4 : ℕ) : ℚ)) ^ ((n + 3) ^ 2) * (((n + 4 : ℕ) : ℚ)) ^ (2 * (n + 3) + 1)
      = (((n + 3).factorial : ℚ)) ^ (2 * (n + 3)) * (((n + 4 : ℕ) : ℚ)) ^ (2 * (n + 3) + 1) *
          (((n + 4 : ℕ) : ℚ)) ^ ((n + 3) ^ 2) := by ring
    _ ≤ (((n + 3).factorial : ℚ)) ^ (2 * (n + 3)) * (((n + 4 : ℕ) : ℚ)) ^ (2 * (n + 3) + 1) *
          ((((n + 4 : ℕ) : ℚ)) * (((n + 3).factorial : ℚ)) ^ 2 *
            (((n + 3 : ℕ) : ℚ)) ^ ((n + 3) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpow_step (by positivity)
    _ = (((n + 3).factorial : ℚ)) ^ (2 * (n + 3)) * (((n + 4 : ℕ) : ℚ)) ^ (2 * (n + 3) + 1) *
          ((((n + 4 : ℕ) : ℚ)) * (((n + 3).factorial : ℚ)) ^ 2) *
          (((n + 3 : ℕ) : ℚ)) ^ ((n + 3) ^ 2) := by ring

/-- **Brégman–Minc Upper Bound**: for all `n : ℕ`,
\[
  L(n) \le \prod_{j=1}^n (j!)^{n/j}.
\] -/
theorem bregman_upper_bound (n : ℕ) :
    (squareCount (Fin n) : ℝ) ≤ ∏ j ∈ Finset.Icc 1 n, (Real.bregmanWeight j) ^ n := by
  have hrec : ∀ k : ℕ, k ≤ n →
      (rectCount k n : ℝ) ≤ ∏ i ∈ Finset.range k, (Real.bregmanWeight (n - i)) ^ n := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < n := hk
      calc (rectCount (k + 1) n : ℝ)
          ≤ (Real.bregmanWeight (n - k)) ^ n * (rectCount k n : ℝ) := rectCount_succ_upper hk_lt
        _ ≤ (Real.bregmanWeight (n - k)) ^ n *
              ∏ i ∈ Finset.range k, (Real.bregmanWeight (n - i)) ^ n :=
            mul_le_mul_of_nonneg_left (ih hk_lt.le) (pow_nonneg (Real.bregmanWeight_nonneg _) n)
        _ = ∏ i ∈ Finset.range (k + 1), (Real.bregmanWeight (n - i)) ^ n :=
            (Finset.prod_range_succ_comm (fun i ↦ (Real.bregmanWeight (n - i)) ^ n) k).symm
  have hfull := hrec n le_rfl
  rw [rectCount_self] at hfull
  have href : (∏ i ∈ Finset.range n, (Real.bregmanWeight (n - i)) ^ n) =
      ∏ i ∈ Finset.range n, (Real.bregmanWeight (i + 1)) ^ n := by
    rw [← Finset.prod_range_reflect (fun i ↦ (Real.bregmanWeight (i + 1)) ^ n) n]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have := Finset.mem_range.mp hx
    have hx' : n - 1 - x + 1 = n - x := by omega
    rw [hx']
  have hicc : (∏ i ∈ Finset.range n, (Real.bregmanWeight (i + 1)) ^ n) =
      ∏ j ∈ Finset.Icc 1 n, (Real.bregmanWeight j) ^ n := by
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun _ _ ↦ rfl)
  exact hfull.trans_eq (href.trans hicc)

/-- AM–GM upper bound on `Real.bregmanWeight`: `(j!)^{1/j} ≤ (j + 1) / 2` for all `j ≥ 1`. -/
theorem bregmanWeight_le_add_one_div_two {j : ℕ} (hj : 0 < j) :
    Real.bregmanWeight j ≤ ((j : ℝ) + 1) / 2 := by
  have hj_real : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hw_nonneg : ∀ i ∈ Finset.Icc 1 j, (0 : ℝ) ≤ (j : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hj_real.le
  have hw_sum : ∑ _i ∈ Finset.Icc 1 j, (j : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc]
    simp [hj_real.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.Icc 1 j) (fun _ ↦ (j : ℝ)⁻¹)
    (fun i ↦ (i : ℝ)) hw_nonneg hw_sum (fun _ _ ↦ Nat.cast_nonneg _)
  have hsum : (∑ i ∈ Finset.Icc 1 j, (j : ℝ)⁻¹ * (i : ℝ)) = ((j : ℝ) + 1) / 2 := by
    rw [← Finset.mul_sum]
    have hnat_sum : ∀ m : ℕ, 2 * (∑ i ∈ Finset.Icc 1 m, i) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
        ring
    have hcast : ((2 * ∑ i ∈ Finset.Icc 1 j, i : ℕ) : ℝ) = ((j * (j + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (hnat_sum j)
    push_cast at hcast
    have hreal_sum : (∑ i ∈ Finset.Icc 1 j, (i : ℝ)) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by linarith
    rw [hreal_sum]
    field_simp [hj_real.ne']
  have hpow_le : (∏ i ∈ Finset.Icc 1 j, (i : ℝ) ^ (j : ℝ)⁻¹) ^ j ≤ (((j : ℝ) + 1) / 2) ^ j :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hgm.trans_eq hsum) j
  have hpow_lhs : (∏ i ∈ Finset.Icc 1 j, (i : ℝ) ^ (j : ℝ)⁻¹) ^ j =
      (Real.bregmanWeight j) ^ j := by
    rw [← Finset.prod_pow,
      Real.bregmanWeight_of_pos hj, one_div, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hj_real.ne', Real.rpow_one]
    have hterm : ∀ i ∈ Finset.Icc 1 j, ((i : ℝ) ^ (j : ℝ)⁻¹) ^ j = (i : ℝ) := fun i _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        inv_mul_cancel₀ hj_real.ne', Real.rpow_one]
    rw [Finset.prod_congr rfl hterm]
    have hnat_prod : ∀ m : ℕ, (∏ i ∈ Finset.Icc 1 m, i) = m.factorial := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]
    have hreal_prod : (∏ i ∈ Finset.Icc 1 j, (i : ℝ)) = ((∏ i ∈ Finset.Icc 1 j, i : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hreal_prod, hnat_prod j]
  exact le_of_pow_le_pow_left₀ hj.ne' (by positivity) (hpow_lhs ▸ hpow_le)

/-- Closed-form AM–GM / Brégman upper bound `L(n) ≤ ((n + 1)! / 2^n)^n` for all `n : ℕ`. -/
theorem squareCount_le_factorial_succ_div_two_pow (n : ℕ) :
    (squareCount (Fin n) : ℝ) ≤ (((n + 1).factorial : ℝ) / (2 : ℝ) ^ n) ^ n := by
  calc (squareCount (Fin n) : ℝ)
      ≤ ∏ j ∈ Finset.Icc 1 n, (Real.bregmanWeight j) ^ n := bregman_upper_bound n
    _ ≤ ∏ j ∈ Finset.Icc 1 n, (((j : ℝ) + 1) / 2) ^ n := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (Real.bregmanWeight_nonneg j) n)
          fun j hj ↦ pow_le_pow_left₀ (Real.bregmanWeight_nonneg j)
            (bregmanWeight_le_add_one_div_two (Finset.mem_Icc.mp hj).1) n
    _ = (((n + 1).factorial : ℝ) / (2 : ℝ) ^ n) ^ n := by
        rw [Finset.prod_pow,
          Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
        have hnat_succ : ∀ m : ℕ, (∏ j ∈ Finset.Icc 1 m, (j + 1)) = (m + 1).factorial := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, mul_comm,
              ← Nat.factorial_succ]
        have hreal_succ : (∏ j ∈ Finset.Icc 1 n, ((j : ℝ) + 1)) =
            ((∏ j ∈ Finset.Icc 1 n, (j + 1) : ℕ) : ℝ) := by
          push_cast
          rfl
        rw [hreal_succ, hnat_succ n]
        simp

/-- Cleared-denominator natural-number Brégman–AM–GM upper bound `L(n) * 2^{n^2} ≤ ((n + 1)!)^n`
for all `n : ℕ`. -/
theorem squareCount_mul_two_pow_le_factorial_succ_pow (n : ℕ) :
    squareCount (Fin n) * 2 ^ (n ^ 2) ≤ ((n + 1).factorial) ^ n := by
  have h := squareCount_le_factorial_succ_div_two_pow n
  rw [div_pow, ← pow_mul, show n * n = n ^ 2 by ring,
    le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (n ^ 2))] at h
  exact_mod_cast h

end PermanentBounds

end LatinSquare
