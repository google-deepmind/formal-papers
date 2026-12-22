module

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Idempotents

/-!
# Invertible Matrices over Zero-Sum-Free Semirings

Over a zero-sum-free unital semiring (an *antiring*), the absence of additive inverses rigidly
constrains off-diagonal cancellation in matrix products. Following Tan and Dolžan–Oblak, this
module develops matrix inheritance of `IsZeroSumFree`, the collapse of finite left-cancellative
zero-sum-free additive monoids, collapse of complete orthogonal idempotents over entire semirings,
monomial matrix units over arbitrary semirings, the Dolžan–Oblak characterization of invertible
matrices over commutative zero-sum-free semirings via complete orthogonal idempotents of
permutation matrices, and the classification and enumeration of invertible matrices as monomial
matrices over arbitrary (not necessarily commutative) entire zero-sum-free semirings.

## Main declarations

* `Matrix.instIsZeroSumFree`: entrywise zero-sum-freeness of `Matrix m n S` whenever `S` is
  zero-sum-free.
* `subsingleton_of_finite_of_isLeftCancelAdd_of_isZeroSumFree`,
  `infinite_of_nontrivial_of_isLeftCancelAdd_of_isZeroSumFree`,
  `IsZeroSumFree.nat_infinite_cancellative_nontrivial`: every finite left-cancellative
  zero-sum-free additive monoid is subsingleton, whereas `ℕ` is an infinite nontrivial cancellative
  zero-sum-free commutative semiring.
* `CompleteOrthogonalIdempotents.exists_eq_single_of_noZeroDivisors`: over any nontrivial semiring
  without zero divisors, every complete family of orthogonal idempotents equals `Pi.single i 1` for
  some index `i`.
* `Matrix.monomialUnit`, `Matrix.val_monomialUnit`, `Matrix.val_inv_monomialUnit`,
  `Matrix.diagonal_mul_permMatrix_apply`, `Matrix.permMatrix_mul_diagonal_apply`,
  `Matrix.isUnit_diagonal_mul_permMatrix`, `Matrix.diagonal_mul_permMatrix_inj`: monomial matrix
  units `diag(d) * P_σ` with explicit two-sided inverse `P_{σ⁻¹} * diag(d⁻¹)` and injectivity of
  `(d, σ) ↦ diag(d) * P_σ` over nontrivial semirings.
* `Matrix.isUnit_sum_smul_permMatrix_of_completeOrthogonalIdempotents`,
  `Matrix.isUnit_iff_exists_completeOrthogonalIdempotents_permMatrix`: the Dolžan–Oblak theorem
  characterizing `IsUnit A` over commutative zero-sum-free semirings by
  `A = diag(d) * ∑ σ, a σ • P_σ` for `d : n → Sˣ` and `CompleteOrthogonalIdempotents a`.
* `Matrix.isUnit_iff_exists_diagonal_mul_permMatrix`, `Matrix.monomialUnitsEquiv`,
  `Matrix.natCard_units_of_isZeroSumFree`, `Matrix.card_units_of_isZeroSumFree`: over any (not
  necessarily commutative) entire zero-sum-free semiring, invertible matrices are precisely
  monomial matrices, inducing `((n → Sˣ) × Equiv.Perm n) ≃ (Matrix n n S)ˣ` and
  `|(Matrix n n S)ˣ| = (Fintype.card n)! * |Sˣ| ^ Fintype.card n` when `S` is nontrivial.
* `Matrix.natCard_units_fin_three_nat`, `Matrix.card_units_fin_three_boolSemifield`,
  `Matrix.exists_isUnit_not_monomial_boolSemifield_prod`,
  `Matrix.isUnit_and_not_monomial_upperTriangular_zmod_two`: explicit unit counts on
  `Matrix (Fin 3) (Fin 3) ℕ` and `Matrix (Fin 3) (Fin 3) BoolSemifield` together with
  counterexamples on `BoolSemifield × BoolSemifield` (without `NoZeroDivisors`) and `ZMod 2`
  (without `IsZeroSumFree`).

## References

* David Dolžan, *The unitary Cayley graph of a semiring*, arXiv:2311.08018 (2023) (source
  licensed under CC BY 4.0).
-/

/-! ### Zero-sum-free matrices and finite left-cancellative collapse -/

/-- Entrywise addition equips `Matrix m n S` with `IsZeroSumFree` whenever `S` is zero-sum-free. -/
public instance Matrix.instIsZeroSumFree {m n S : Type*} [AddZeroClass S] [IsZeroSumFree S] :
    IsZeroSumFree (Matrix m n S) where
  eq_zero_of_add_eq_zero_left hab :=
    Matrix.ext fun i j ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_left (congr_fun₂ hab i j)
  eq_zero_of_add_eq_zero_right hab :=
    Matrix.ext fun i j ↦ IsZeroSumFree.eq_zero_of_add_eq_zero_right (congr_fun₂ hab i j)

/-- Every finite left-cancellative zero-sum-free additive monoid is subsingleton. -/
public theorem subsingleton_of_finite_of_isLeftCancelAdd_of_isZeroSumFree (M : Type*)
    [AddMonoid M] [Finite M] [IsLeftCancelAdd M] [IsZeroSumFree M] : Subsingleton M := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun a ↦ ?_
  obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp (add_right_injective a)) 0
  exact IsZeroSumFree.eq_zero_of_add_eq_zero_left hb

/-- Every nontrivial left-cancellative zero-sum-free additive monoid is infinite. -/
public theorem infinite_of_nontrivial_of_isLeftCancelAdd_of_isZeroSumFree (M : Type*)
    [AddMonoid M] [Nontrivial M] [IsLeftCancelAdd M] [IsZeroSumFree M] : Infinite M :=
  not_finite_iff_infinite.mp fun _ ↦
    not_subsingleton M (subsingleton_of_finite_of_isLeftCancelAdd_of_isZeroSumFree M)

/-- `ℕ` is an infinite nontrivial cancellative zero-sum-free semiring. -/
public theorem IsZeroSumFree.nat_infinite_cancellative_nontrivial :
    Infinite ℕ ∧ Nontrivial ℕ ∧ IsCancelAdd ℕ ∧ IsZeroSumFree ℕ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ### Complete orthogonal idempotents over entire semirings -/

/-- Over a nontrivial semiring without zero divisors, every complete family of orthogonal
idempotents concentrates at a single index: `e = Pi.single i 1` for some `i : ι`. -/
public theorem CompleteOrthogonalIdempotents.exists_eq_single_of_noZeroDivisors
    {ι S : Type*} [Fintype ι] [DecidableEq ι] [Semiring S] [NoZeroDivisors S] [Nontrivial S]
    {e : ι → S} (he : CompleteOrthogonalIdempotents e) :
    ∃ i : ι, e = Pi.single i 1 := by
  have hex : ∃ i : ι, e i ≠ 0 := by
    by_contra! hall
    have h1 : (1 : S) = 0 := by
      rw [← he.complete]
      simp [hall]
    exact one_ne_zero h1
  obtain ⟨i, hi⟩ := hex
  have hzero : ∀ j : ι, j ≠ i → e j = 0 := fun j hji ↦ by
    rcases mul_eq_zero.mp (he.ortho hji.symm) with h0 | h0
    · exact absurd h0 hi
    · exact h0
  have hei : e i = 1 := by
    rw [← he.complete, Finset.sum_eq_single i (fun j _ hji ↦ hzero j hji) (by simp)]
  refine ⟨i, funext fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · simp [hei]
  · simp [hji, hzero j hji]

namespace Matrix

/-! ### Monomial matrix units over arbitrary semirings -/

section MonomialSemiring

variable {n S : Type*} [Fintype n] [DecidableEq n] [Semiring S]

omit [Fintype n] in
private lemma permMatrix_apply_eq (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix S i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Entrywise evaluation of `Matrix.diagonal d * σ.permMatrix S`. -/
@[grind =]
public theorem diagonal_mul_permMatrix_apply (d : n → S) (σ : Equiv.Perm n) (i j : n) :
    (Matrix.diagonal d * σ.permMatrix S) i j = if σ i = j then d i else 0 := by
  rw [Matrix.diagonal_mul, permMatrix_apply_eq]
  split_ifs <;> simp

/-- Entrywise evaluation of `σ.permMatrix S * Matrix.diagonal d`. -/
@[grind =]
public theorem permMatrix_mul_diagonal_apply (σ : Equiv.Perm n) (d : n → S) (i j : n) :
    (σ.permMatrix S * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
  rw [Matrix.mul_diagonal, permMatrix_apply_eq]
  split_ifs <;> simp

/-- The monomial matrix unit `diag(d) * P_σ` in `(Matrix n n S)ˣ` attached to a tuple of units
`d : n → Sˣ` and a permutation `σ : Equiv.Perm n`, with explicit two-sided inverse
`P_{σ⁻¹} * diag(d⁻¹)`. -/
@[expose] public def monomialUnit (d : n → Sˣ) (σ : Equiv.Perm n) : (Matrix n n S)ˣ where
  val := Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S
  inv := (σ⁻¹).permMatrix S * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val)
  val_inv := by
    calc
      (Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S) *
          ((σ⁻¹).permMatrix S * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val))
        = Matrix.diagonal (fun i ↦ (d i : S)) *
            (σ.permMatrix S * (σ⁻¹).permMatrix S) *
            Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (d i : S)) *
            Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val) := by
          rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one, Matrix.mul_one]
      _ = 1 := by simp
  inv_val := by
    calc
      ((σ⁻¹).permMatrix S * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val)) *
          (Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S)
        = (σ⁻¹).permMatrix S *
            (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val) *
              Matrix.diagonal (fun i ↦ (d i : S))) *
            σ.permMatrix S := by
          simp only [Matrix.mul_assoc]
      _ = (σ⁻¹).permMatrix S * σ.permMatrix S := by
          simp
      _ = 1 := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Explicit definition of `Matrix.monomialUnit` as a `Units` structure. -/
public theorem monomialUnit_def (d : n → Sˣ) (σ : Equiv.Perm n) :
    monomialUnit d σ =
      ⟨Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S,
        (σ⁻¹).permMatrix S * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val),
        (monomialUnit d σ).val_inv, (monomialUnit d σ).inv_val⟩ := rfl

@[simp, grind =]
public theorem val_monomialUnit (d : n → Sˣ) (σ : Equiv.Perm n) :
    ((monomialUnit d σ : (Matrix n n S)ˣ) : Matrix n n S) =
      Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S := rfl

@[simp, grind =]
public theorem val_inv_monomialUnit (d : n → Sˣ) (σ : Equiv.Perm n) :
    (↑(monomialUnit d σ)⁻¹ : Matrix n n S) =
      (σ⁻¹).permMatrix S * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Sˣ).val) := rfl

/-- Every monomial matrix `diag(d) * P_σ` with unit diagonal entries is a unit in `Matrix n n S`. -/
public theorem isUnit_diagonal_mul_permMatrix (d : n → Sˣ) (σ : Equiv.Perm n) :
    IsUnit (Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S) :=
  (monomialUnit d σ).isUnit

/-- Over a nontrivial semiring, the monomial matrix parametrization `(d, σ) ↦ diag(d) * P_σ` is
injective. -/
@[simp]
public theorem diagonal_mul_permMatrix_inj [Nontrivial S] {d₁ d₂ : n → Sˣ}
    {σ₁ σ₂ : Equiv.Perm n} :
    Matrix.diagonal (fun i ↦ (d₁ i : S)) * σ₁.permMatrix S =
      Matrix.diagonal (fun i ↦ (d₂ i : S)) * σ₂.permMatrix S ↔ d₁ = d₂ ∧ σ₁ = σ₂ := by
  constructor
  · intro hEq
    have hσ : σ₁ = σ₂ := by
      ext i
      have hentry :
          (Matrix.diagonal (fun k ↦ (d₁ k : S)) * σ₁.permMatrix S) i (σ₁ i) =
            (Matrix.diagonal (fun k ↦ (d₂ k : S)) * σ₂.permMatrix S) i (σ₁ i) :=
        congr_fun₂ hEq i (σ₁ i)
      simp only [diagonal_mul_permMatrix_apply, ↓reduceIte] at hentry
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte] at hentry
      exact Units.ne_zero (d₁ i) hentry
    subst hσ
    refine ⟨funext fun i ↦ Units.ext ?_, rfl⟩
    have hentry :
        (Matrix.diagonal (fun k ↦ (d₁ k : S)) * σ₁.permMatrix S) i (σ₁ i) =
          (Matrix.diagonal (fun k ↦ (d₂ k : S)) * σ₁.permMatrix S) i (σ₁ i) :=
      congr_fun₂ hEq i (σ₁ i)
    simpa [diagonal_mul_permMatrix_apply] using hentry
  · rintro ⟨rfl, rfl⟩
    rfl

end MonomialSemiring

/-! ### Off-diagonal vanishing for matrix inverses over zero-sum-free semirings -/

private lemma entry_mul_eq_zero_of_mul_eq_one {n S : Type*} [Fintype n] [DecidableEq n]
    [Semiring S] [IsZeroSumFree S] {A B : Matrix n n S} (hAB : A * B = 1) {i k : n}
    (hik : i ≠ k) (j : n) : A i j * B j k = 0 := by
  have hsum : ∑ l : n, A i l * B l k = 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, hik] using congr_fun₂ hAB i k
  exact (Finset.sum_eq_zero_iff_of_isZeroSumFree Finset.univ _).mp hsum j (Finset.mem_univ j)

/-! ### Dolžan–Oblak theorem over commutative zero-sum-free semirings -/

section DolzanOblak

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommSemiring S]

private lemma sum_smul_permMatrix_mul_eq_one {a : Equiv.Perm n → S}
    (ha : CompleteOrthogonalIdempotents a) (f g : Equiv.Perm n → Equiv.Perm n)
    (hfg : ∀ σ, g σ * f σ = 1) :
    (∑ σ : Equiv.Perm n, a σ • (f σ).permMatrix S) *
      (∑ τ : Equiv.Perm n, a τ • (g τ).permMatrix S) = 1 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← permMatrix_mul]
  have hinner : ∀ σ : Equiv.Perm n,
      ∑ τ : Equiv.Perm n, (a σ * a τ) • (g τ * f σ).permMatrix S =
        a σ • (1 : Matrix n n S) := by
    intro σ
    rw [Finset.sum_eq_single σ]
    · rw [(ha.idem σ).eq, hfg σ, permMatrix_one]
    · intro τ _ hτσ
      rw [ha.ortho hτσ.symm, zero_smul]
    · simp
  simp_rw [hinner, ← Finset.sum_smul, ha.complete, one_smul]

/-- Any complete orthogonal idempotent combination `∑ σ, a σ • σ.permMatrix S` of permutation
matrices over a commutative semiring is a unit in `Matrix n n S`. -/
public theorem isUnit_sum_smul_permMatrix_of_completeOrthogonalIdempotents
    {a : Equiv.Perm n → S} (ha : CompleteOrthogonalIdempotents a) :
    IsUnit (∑ σ : Equiv.Perm n, a σ • σ.permMatrix S) :=
  ⟨⟨∑ σ : Equiv.Perm n, a σ • σ.permMatrix S,
    ∑ τ : Equiv.Perm n, a τ • (τ⁻¹).permMatrix S,
    sum_smul_permMatrix_mul_eq_one ha id Inv.inv inv_mul_cancel,
    sum_smul_permMatrix_mul_eq_one ha Inv.inv id mul_inv_cancel⟩, rfl⟩

omit [DecidableEq n] in
private lemma prod_eq_zero_of_not_injective {e : n → n → S}
    (he_col : ∀ {i k : n} (j : n), i ≠ k → e i j * e k j = 0) {f : n → n}
    (hf : ¬ Function.Injective f) : (∏ i : n, e i (f i)) = 0 := by
  classical
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨i₁, i₂, hfi, hne⟩ := hf
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ e i (f i)) (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ e i (f i))
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
    ← mul_assoc, hfi, he_col (f i₂) hne, zero_mul]

private lemma completeOrthogonalIdempotents_perm_prod {e : n → n → S}
    (he_sum : ∀ i : n, ∑ j : n, e i j = 1)
    (he_row : ∀ (i : n) {j l : n}, j ≠ l → e i j * e i l = 0)
    (he_col : ∀ {i k : n} (j : n), i ≠ k → e i j * e k j = 0) :
    CompleteOrthogonalIdempotents (fun σ : Equiv.Perm n ↦ ∏ i : n, e i (σ i)) := by
  classical
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩
  · intro σ τ hστ
    obtain ⟨i₀, hi₀⟩ := DFunLike.ne_iff.mp hστ
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (he_row i₀ hi₀)
  · have hexpand : (1 : S) = ∑ f : n → n, ∏ i : n, e i (f i) := by
      calc
        (1 : S) = ∏ i : n, ∑ j : n, e i j := by simp [he_sum]
        _ = ∑ f : n → n, ∏ i : n, e i (f i) := Fintype.prod_sum e
    have hbij :
        (∑ σ : Equiv.Perm n, ∏ i : n, e i (σ i)) =
          ∑ f ∈ Finset.univ.filter (Function.Injective : (n → n) → Prop),
            ∏ i : n, e i (f i) := by
      refine Finset.sum_bij (fun (σ : Equiv.Perm n) _ ↦ (σ : n → n)) ?_ ?_ ?_ ?_
      · intro σ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩
      · intro σ₁ _ σ₂ _ hEq
        exact DFunLike.coe_injective hEq
      · intro f hf
        have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        let σ : Equiv.Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        exact ⟨σ, Finset.mem_univ σ, funext fun i ↦ Equiv.ofBijective_apply f _ i⟩
      · intro _ _
        rfl
    rw [hbij, hexpand, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (Function.Injective : (n → n) → Prop)]
    have hnoninj :
        (∑ f ∈ Finset.univ.filter (fun f : n → n ↦ ¬ Function.Injective f),
          ∏ i : n, e i (f i)) = 0 :=
      Finset.sum_eq_zero fun f hf ↦
        prod_eq_zero_of_not_injective he_col (Finset.mem_filter.mp hf).2
    rw [hnoninj, add_zero]

private lemma sum_perm_prod_smul_permMatrix_apply {e : n → n → S}
    (he_sum : ∀ i : n, ∑ j : n, e i j = 1)
    (he_row : ∀ (i : n) {j l : n}, j ≠ l → e i j * e i l = 0)
    (he_col : ∀ {i k : n} (j : n), i ≠ k → e i j * e k j = 0) (i₀ j₀ : n) :
    (∑ σ : Equiv.Perm n, (∏ i : n, e i (σ i)) • σ.permMatrix S) i₀ j₀ = e i₀ j₀ := by
  have he_idem : e i₀ j₀ * e i₀ j₀ = e i₀ j₀ := by
    calc
      e i₀ j₀ * e i₀ j₀ = ∑ l : n, e i₀ j₀ * e i₀ l := by
        rw [Finset.sum_eq_single j₀]
        · intro l _ hlj
          exact he_row i₀ hlj.symm
        · simp
      _ = e i₀ j₀ * ∑ l : n, e i₀ l := (Finset.mul_sum _ _ _).symm
      _ = e i₀ j₀ := by rw [he_sum i₀, mul_one]
  have hcoi := completeOrthogonalIdempotents_perm_prod he_sum he_row he_col
  have hterm : ∀ σ : Equiv.Perm n,
      e i₀ j₀ * (∏ i : n, e i (σ i)) =
        if σ i₀ = j₀ then ∏ i : n, e i (σ i) else 0 := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ e i (σ i)) (Finset.mem_univ i₀), ← mul_assoc]
    split_ifs with hσ
    · rw [hσ, he_idem]
    · rw [he_row i₀ (Ne.symm hσ), zero_mul]
  calc
    (∑ σ : Equiv.Perm n, (∏ i : n, e i (σ i)) • σ.permMatrix S) i₀ j₀
      = ∑ σ : Equiv.Perm n, (∏ i : n, e i (σ i)) * σ.permMatrix S i₀ j₀ := by
        simp [Matrix.sum_apply]
    _ = ∑ σ : Equiv.Perm n, if σ i₀ = j₀ then ∏ i : n, e i (σ i) else 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [permMatrix_apply_eq]
        split_ifs <;> simp
    _ = ∑ σ : Equiv.Perm n, e i₀ j₀ * ∏ i : n, e i (σ i) := by
        simp_rw [← hterm]
    _ = e i₀ j₀ * ∑ σ : Equiv.Perm n, ∏ i : n, e i (σ i) := (Finset.mul_sum _ _ _).symm
    _ = e i₀ j₀ := by rw [hcoi.complete, mul_one]

/-- **Dolžan–Oblak Theorem**: Over a commutative zero-sum-free semiring `S`, a square matrix
`A : Matrix n n S` is a unit if and only if `A = diag(d) * ∑ σ, a σ • σ.permMatrix S` for a tuple
of units `d : n → Sˣ` and a complete family of orthogonal idempotents `a : Equiv.Perm n → S`. -/
public theorem isUnit_iff_exists_completeOrthogonalIdempotents_permMatrix [IsZeroSumFree S]
    (A : Matrix n n S) :
    IsUnit A ↔ ∃ (d : n → Sˣ) (a : Equiv.Perm n → S),
      CompleteOrthogonalIdempotents a ∧
        A = Matrix.diagonal (fun i ↦ (d i : S)) * ∑ σ : Equiv.Perm n, a σ • σ.permMatrix S := by
  constructor
  · rintro ⟨u, rfl⟩
    let A₀ : Matrix n n S := u.val
    let B₀ : Matrix n n S := u.inv
    have hAB : A₀ * B₀ = 1 := u.val_inv
    have hBA : B₀ * A₀ = 1 := u.inv_val
    let dVal : n → S := fun i ↦ ∑ j : n, A₀ i j
    let cVal : n → S := fun i ↦ ∑ k : n, B₀ k i
    let e : n → n → S := fun i j ↦ A₀ i j * B₀ j i
    have hd_mul : ∀ i : n, dVal i * cVal i = 1 := fun i ↦ by
      calc
        dVal i * cVal i = ∑ j : n, ∑ k : n, A₀ i j * B₀ k i := by
          dsimp only [dVal, cVal]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
        _ = ∑ j : n, A₀ i j * B₀ j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · intro k _ hkj
            rw [mul_comm, entry_mul_eq_zero_of_mul_eq_one hBA hkj i]
          · simp
        _ = (A₀ * B₀) i i := by simp only [Matrix.mul_apply]
        _ = 1 := by simp [hAB]
    let d : n → Sˣ := fun i ↦ ⟨dVal i, cVal i, hd_mul i, mul_comm (cVal i) (dVal i) ▸ hd_mul i⟩
    have hde : ∀ i j : n, dVal i * e i j = A₀ i j := fun i j ↦ by
      have heA : e i j * A₀ i j = A₀ i j := by
        have h1 : (B₀ * A₀) j j = 1 := by simp [hBA]
        calc
          e i j * A₀ i j = ∑ k : n, (A₀ i j * B₀ j k) * A₀ k j := by
            rw [Finset.sum_eq_single i]
            · intro k _ hki
              rw [entry_mul_eq_zero_of_mul_eq_one hAB hki.symm j, zero_mul]
            · simp
          _ = A₀ i j * (B₀ * A₀) j j := by
            simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
          _ = A₀ i j := by rw [h1, mul_one]
      calc
        dVal i * e i j = ∑ l : n, A₀ i l * (A₀ i j * B₀ j i) := by
          simp only [dVal, e, Finset.sum_mul]
        _ = A₀ i j * (A₀ i j * B₀ j i) := by
          rw [Finset.sum_eq_single j]
          · intro l _ hlj
            have h0 : B₀ j i * A₀ i l = 0 :=
              entry_mul_eq_zero_of_mul_eq_one hBA hlj.symm i
            calc
              A₀ i l * (A₀ i j * B₀ j i) = A₀ i j * (B₀ j i * A₀ i l) := by ac_rfl
              _ = 0 := by rw [h0, mul_zero]
          · simp
        _ = e i j * A₀ i j := mul_comm _ _
        _ = A₀ i j := heA
    have he_sum : ∀ i : n, ∑ j : n, e i j = 1 := fun i ↦ by
      simpa [e, Matrix.mul_apply] using congr_fun₂ hAB i i
    have he_row : ∀ (i : n) {j l : n}, j ≠ l → e i j * e i l = 0 := fun i {j l} hjl ↦ by
      have h0 : B₀ j i * A₀ i l = 0 := entry_mul_eq_zero_of_mul_eq_one hBA hjl i
      calc
        e i j * e i l = A₀ i j * (B₀ j i * A₀ i l) * B₀ l i := by
          simp only [e, mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    have he_col : ∀ {i k : n} (j : n), i ≠ k → e i j * e k j = 0 := fun {i k} j hik ↦ by
      have h0 : A₀ i j * B₀ j k = 0 := entry_mul_eq_zero_of_mul_eq_one hAB hik j
      calc
        e i j * e k j = (A₀ i j * B₀ j k) * (B₀ j i * A₀ k j) := by
          dsimp only [e]
          ac_rfl
        _ = 0 := by rw [h0, zero_mul]
    refine ⟨d, fun σ ↦ ∏ i : n, e i (σ i),
      completeOrthogonalIdempotents_perm_prod he_sum he_row he_col, ?_⟩
    ext i₀ j₀
    rw [Matrix.diagonal_mul, sum_perm_prod_smul_permMatrix_apply he_sum he_row he_col]
    exact (hde i₀ j₀).symm
  · rintro ⟨d, a, ha, rfl⟩
    have hd : IsUnit (Matrix.diagonal (fun i ↦ (d i : S))) := by
      simpa using isUnit_diagonal_mul_permMatrix d (1 : Equiv.Perm n)
    exact hd.mul (isUnit_sum_smul_permMatrix_of_completeOrthogonalIdempotents ha)

end DolzanOblak

/-! ### Monomial units over arbitrary entire zero-sum-free semirings -/

section EntireAntiring

private lemma exists_diagonal_mul_permMatrix_of_mul_eq_one {n S : Type*} [Fintype n] [DecidableEq n]
    [Semiring S] [NoZeroDivisors S] [IsZeroSumFree S] {A₀ B₀ : Matrix n n S}
    (hAB : A₀ * B₀ = 1) (hBA : B₀ * A₀ = 1) :
    ∃ (d : n → Sˣ) (σ : Equiv.Perm n),
      A₀ = Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact ⟨fun _ ↦ 1, 1, Subsingleton.elim _ _⟩
  have hex : ∀ i : n, ∃ j : n, A₀ i j * B₀ j i ≠ 0 := fun i ↦ by
    by_contra! hall
    have h1 : (1 : S) = 0 := by
      have hdiag : ∑ j : n, A₀ i j * B₀ j i = 1 := by
        simpa [Matrix.mul_apply] using congr_fun₂ hAB i i
      simpa [hall] using hdiag.symm
    exact one_ne_zero h1
  let f : n → n := fun i ↦ Classical.choose (hex i)
  have hf : ∀ i : n, A₀ i (f i) * B₀ (f i) i ≠ 0 :=
    fun i ↦ Classical.choose_spec (hex i)
  have hA_ne : ∀ i : n, A₀ i (f i) ≠ 0 := fun i ↦ left_ne_zero_of_mul (hf i)
  have hB_ne : ∀ i : n, B₀ (f i) i ≠ 0 := fun i ↦ right_ne_zero_of_mul (hf i)
  have hA_row : ∀ (i : n) {l : n}, l ≠ f i → A₀ i l = 0 := fun i {l} hlf ↦ by
    rcases mul_eq_zero.mp (entry_mul_eq_zero_of_mul_eq_one hBA hlf.symm i) with h0 | h0
    · exact absurd h0 (hB_ne i)
    · exact h0
  have hA_col : ∀ {k : n} (i : n), k ≠ i → A₀ k (f i) = 0 := fun {k} i hki ↦ by
    rcases mul_eq_zero.mp (entry_mul_eq_zero_of_mul_eq_one hAB hki (f i)) with h0 | h0
    · exact h0
    · exact absurd h0 (hB_ne i)
  have hf_inj : Function.Injective f := fun i₁ i₂ hfi ↦ by
    by_contra hne
    have h0 : A₀ i₁ (f i₂) = 0 := hA_col i₂ hne
    rw [← hfi] at h0
    exact hA_ne i₁ h0
  let σ : Equiv.Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : ∀ i : n, σ i = f i := fun i ↦ Equiv.ofBijective_apply f _ i
  have hright : ∀ i : n, A₀ i (σ i) * B₀ (σ i) i = 1 := fun i ↦ by
    rw [hσ]
    calc
      A₀ i (f i) * B₀ (f i) i = ∑ l : n, A₀ i l * B₀ l i := by
        rw [Finset.sum_eq_single (f i)]
        · intro l _ hlf
          rw [hA_row i hlf, zero_mul]
        · simp
      _ = (A₀ * B₀) i i := by simp only [Matrix.mul_apply]
      _ = 1 := by simp [hAB]
  have hleft : ∀ i : n, B₀ (σ i) i * A₀ i (σ i) = 1 := fun i ↦ by
    rw [hσ]
    calc
      B₀ (f i) i * A₀ i (f i) = ∑ k : n, B₀ (f i) k * A₀ k (f i) := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          rw [hA_col i hki, mul_zero]
        · simp
      _ = (B₀ * A₀) (f i) (f i) := by simp only [Matrix.mul_apply]
      _ = 1 := by simp [hBA]
  let d : n → Sˣ := fun i ↦ ⟨A₀ i (σ i), B₀ (σ i) i, hright i, hleft i⟩
  refine ⟨d, σ, ?_⟩
  ext i l
  rw [diagonal_mul_permMatrix_apply]
  split_ifs with hσl
  · simp [d, hσl]
  · exact hA_row i (by rwa [ne_comm, ← hσ])

/-- Over an entire zero-sum-free semiring (not assumed commutative), a square matrix is a unit if
and only if it is a monomial matrix `diag(d) * P_σ` for some `d : n → Sˣ` and `σ : Equiv.Perm n`. -/
public theorem isUnit_iff_exists_diagonal_mul_permMatrix {n S : Type*} [Fintype n]
    [DecidableEq n] [Semiring S] [NoZeroDivisors S] [IsZeroSumFree S] (A : Matrix n n S) :
    IsUnit A ↔ ∃ (d : n → Sˣ) (σ : Equiv.Perm n),
      A = Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S := by
  constructor
  · rintro ⟨u, rfl⟩
    exact exists_diagonal_mul_permMatrix_of_mul_eq_one u.val_inv u.inv_val
  · rintro ⟨d, σ, rfl⟩
    exact isUnit_diagonal_mul_permMatrix d σ

/-- The canonical bijection `((n → Sˣ) × Equiv.Perm n) ≃ (Matrix n n S)ˣ` sending `(d, σ)` to
`Matrix.monomialUnit d σ` over any nontrivial entire zero-sum-free semiring `S`. -/
@[expose] public noncomputable def monomialUnitsEquiv (n S : Type*) [Fintype n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] :
    ((n → Sˣ) × Equiv.Perm n) ≃ (Matrix n n S)ˣ :=
  Equiv.ofBijective (fun p ↦ monomialUnit p.1 p.2)
    ⟨by
      rintro ⟨d₁, σ₁⟩ ⟨d₂, σ₂⟩ hEq
      have hval :
          Matrix.diagonal (fun i ↦ (d₁ i : S)) * σ₁.permMatrix S =
            Matrix.diagonal (fun i ↦ (d₂ i : S)) * σ₂.permMatrix S := by
        simpa [val_monomialUnit] using congrArg Units.val hEq
      obtain ⟨rfl, rfl⟩ := diagonal_mul_permMatrix_inj.mp hval
      rfl,
     fun u ↦ by
      obtain ⟨d, σ, hu⟩ := (isUnit_iff_exists_diagonal_mul_permMatrix u.val).mp u.isUnit
      exact ⟨(d, σ), Units.ext (by simpa [val_monomialUnit] using hu.symm)⟩⟩

@[simp, grind =]
public theorem monomialUnitsEquiv_apply (n S : Type*) [Fintype n] [DecidableEq n] [Semiring S]
    [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] (p : (n → Sˣ) × Equiv.Perm n) :
    monomialUnitsEquiv n S p = monomialUnit p.1 p.2 :=
  Equiv.ofBijective_apply _ _ p

@[simp, grind =]
public theorem monomialUnitsEquiv_symm_monomialUnit (n S : Type*) [Fintype n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S]
    (d : n → Sˣ) (σ : Equiv.Perm n) :
    (monomialUnitsEquiv n S).symm (monomialUnit d σ) = (d, σ) := by
  exact (monomialUnitsEquiv n S).symm_apply_apply (d, σ)

/-- Over any nontrivial entire zero-sum-free semiring `S`, the `Nat.card` of `(Matrix n n S)ˣ`
equals `(Fintype.card n).factorial * Nat.card Sˣ ^ Fintype.card n`. -/
public theorem natCard_units_of_isZeroSumFree (n S : Type*) [Fintype n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] :
    Nat.card (Matrix n n S)ˣ = (Fintype.card n).factorial * Nat.card Sˣ ^ Fintype.card n := by
  rw [← Nat.card_congr (monomialUnitsEquiv n S), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := n), Nat.card_eq_fintype_card (α := Equiv.Perm n),
    Fintype.card_perm, mul_comm]

/-- Over any nontrivial entire zero-sum-free semiring `S` with finite unit group, the cardinality
of `(Matrix n n S)ˣ` equals `(Fintype.card n).factorial * Fintype.card Sˣ ^ Fintype.card n`. -/
public theorem card_units_of_isZeroSumFree (n S : Type*) [Fintype n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] [Fintype Sˣ]
    [Fintype (Matrix n n S)ˣ] :
    Fintype.card (Matrix n n S)ˣ =
      (Fintype.card n).factorial * Fintype.card Sˣ ^ Fintype.card n := by
  rw [Fintype.card_congr (monomialUnitsEquiv n S).symm, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_perm, mul_comm]

end EntireAntiring

/-! ### Concrete unit counts and counterexamples -/

/-- The group of invertible `3 × 3` matrices over `ℕ` has `6` elements. -/
public theorem natCard_units_fin_three_nat :
    Nat.card (Matrix (Fin 3) (Fin 3) ℕ)ˣ = 6 := by
  have hsub : Subsingleton ℕˣ :=
    ⟨fun u v ↦ Units.ext <|
      (Nat.eq_one_of_mul_eq_one_right u.val_inv).trans
        (Nat.eq_one_of_mul_eq_one_right v.val_inv).symm⟩
  rw [natCard_units_of_isZeroSumFree (Fin 3) ℕ, Nat.card_unique]
  decide

/-- The group of invertible `3 × 3` matrices over `BoolSemifield` has `6` elements. -/
public theorem card_units_fin_three_boolSemifield :
    Fintype.card (Matrix (Fin 3) (Fin 3) BoolSemifield)ˣ = 6 := by
  rw [card_units_of_isZeroSumFree (Fin 3) BoolSemifield, Fintype.card_units,
    BoolSemifield.card_eq_two]
  decide

/-- Over the commutative zero-sum-free semiring `BoolSemifield × BoolSemifield` (which has zero
divisors), there exists an invertible `2 × 2` matrix that is not of monomial form `diag(d) * P_σ`.
-/
public theorem exists_isUnit_not_monomial_boolSemifield_prod :
    ∃ A : Matrix (Fin 2) (Fin 2) (BoolSemifield × BoolSemifield),
      IsUnit A ∧ ¬ ∃ (d : Fin 2 → (BoolSemifield × BoolSemifield)ˣ) (σ : Equiv.Perm (Fin 2)),
        A = Matrix.diagonal (fun i ↦ (d i : BoolSemifield × BoolSemifield)) *
          σ.permMatrix (BoolSemifield × BoolSemifield) := by
  let e₁ : BoolSemifield × BoolSemifield := (1, 0)
  let e₂ : BoolSemifield × BoolSemifield := (0, 1)
  let a : Equiv.Perm (Fin 2) → BoolSemifield × BoolSemifield :=
    fun σ ↦ if σ = 1 then e₁ else e₂
  have ha : CompleteOrthogonalIdempotents a := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩
    · intro σ₁ σ₂ hne
      fin_cases σ₁ <;> fin_cases σ₂
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · decide
  refine ⟨∑ σ : Equiv.Perm (Fin 2), a σ • σ.permMatrix (BoolSemifield × BoolSemifield),
    isUnit_sum_smul_permMatrix_of_completeOrthogonalIdempotents ha, ?_⟩
  rintro ⟨d, σ, hEq⟩
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ0 | hσ0
  · have h01 := congr_fun₂ hEq 0 1
    simp only [diagonal_mul_permMatrix_apply, hσ0] at h01
    have hval : (∑ σ : Equiv.Perm (Fin 2),
        a σ • σ.permMatrix (BoolSemifield × BoolSemifield)) 0 1 = (0, 1) := by
      decide
    rw [hval] at h01
    exact (by decide : ((0, 1) : BoolSemifield × BoolSemifield) ≠ 0)
      (h01.trans (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)))
  · have h00 := congr_fun₂ hEq 0 0
    simp only [diagonal_mul_permMatrix_apply, hσ0] at h00
    have hval : (∑ σ : Equiv.Perm (Fin 2),
        a σ • σ.permMatrix (BoolSemifield × BoolSemifield)) 0 0 = (1, 0) := by
      decide
    rw [hval] at h00
    exact (by decide : ((1, 0) : BoolSemifield × BoolSemifield) ≠ 0)
      (h00.trans (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)))

/-- Hypothesis-sharpness witness for `IsZeroSumFree`: over the field `ZMod 2` (commutative and
entire, but not zero-sum-free), the upper unitriangular matrix `Matrix.of ![![1, 1], ![0, 1]]` is a
unit that is not of monomial form `diag(d) * P_σ`. -/
theorem isUnit_and_not_monomial_upperTriangular_zmod_two :
    IsUnit (Matrix.of ![![(1 : ZMod 2), 1], ![0, 1]]) ∧
      ¬ ∃ (d : Fin 2 → (ZMod 2)ˣ) (σ : Equiv.Perm (Fin 2)),
        Matrix.of ![![(1 : ZMod 2), 1], ![0, 1]] =
          Matrix.diagonal (fun i ↦ (d i : ZMod 2)) * σ.permMatrix (ZMod 2) := by
  let U : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![0, 1]]
  have hsq : U * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨⟨U, U, hsq, hsq⟩, rfl⟩, ?_⟩
  rintro ⟨d, σ, hEq⟩
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ0 | hσ0
  · have h01 := congr_fun₂ hEq 0 1
    simp only [diagonal_mul_permMatrix_apply, hσ0] at h01
    have hval : U 0 1 = 1 := by decide
    rw [show Matrix.of ![![(1 : ZMod 2), 1], ![0, 1]] 0 1 = U 0 1 from rfl, hval,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at h01
    exact one_ne_zero h01
  · have h00 := congr_fun₂ hEq 0 0
    simp only [diagonal_mul_permMatrix_apply, hσ0] at h00
    have hval : U 0 0 = 1 := by decide
    rw [show Matrix.of ![![(1 : ZMod 2), 1], ![0, 1]] 0 0 = U 0 0 from rfl, hval,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at h00
    exact one_ne_zero h00

end Matrix
