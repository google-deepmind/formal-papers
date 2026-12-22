module

public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.LinearAlgebra.SymplecticGroup.ElementaryTransvection
public import PaperLib.LinearAlgebra.SymplecticGroup.RelativeElementary
public import PaperLib.LinearAlgebra.GeneralLinearGroup.EuclideanRowReduction

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Kopeiko's Euclidean Generation Lemma for Symplectic Groups

Over any commutative Euclidean domain `R` and any rank `m : ℕ`, every block-diagonal symplectic
matrix in `Matrix.GeneralLinearGroup.stdSymplecticSubgroup m R` is a product of elementary
symplectic transvections, i.e.,
`Matrix.GeneralLinearGroup.stdSymplecticSubgroup m R = symplecticElemSubgroup m R`, proved under
standard Lean axioms by induction on `m` via Euclidean clearing of odd coordinates, hyperbolic
lifting of Euclidean row reduction on even coordinates, and head-tail block stabilization `I₂ ⊥ h`.

## Main declarations

* `Matrix.GeneralLinearGroup.stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain`,
  `Matrix.GeneralLinearGroup.symplecticElemSubgroup_eq_stdSymplecticSubgroup_of_euclideanDomain`,
  `Matrix.GeneralLinearGroup.mem_stdSymplecticSubgroup_iff_mem_symplecticElemSubgroup`:
  Kopeiko's equality `stdSymplecticSubgroup m R = symplecticElemSubgroup m R` over any Euclidean
  domain `R` and any rank `m : ℕ`.
* `Matrix.GeneralLinearGroup.exists_mem_symplecticElemSubgroup_rat_poly_ne_one`,
  `Matrix.GeneralLinearGroup.exists_mem_symplecticElemSubgroup_int_of_stdSymplectic`,
  `Matrix.GeneralLinearGroup.exists_not_mem_symplecticElemSubgroup_rat_poly`:
  positive witnesses over `Polynomial ℚ` and `ℤ`, and a negative witness over `Polynomial ℚ`.

## References

* Ruddarraju Amrutha, Pratyusha Chattopadhyay, *Equality of elementary symplectic group and
  symplectic group*, arXiv:2412.10696 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix.GeneralLinearGroup

section EuclideanGeneration

private theorem fin_val_one {m : ℕ} : ((1 : Fin (2 * (m + 1))) : ℕ) = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private theorem fin_zero_ne_one {m : ℕ} : (0 : Fin (2 * (m + 1))) ≠ 1 :=
  Fin.ne_of_val_ne (by rw [Fin.val_zero, fin_val_one]; omega)

private theorem fin_succ_succ_ne_one {m : ℕ} (k : Fin (2 * m)) :
    k.succ.succ ≠ (1 : Fin (2 * (m + 1))) := by
  intro h; have := congrArg Fin.val h; rw [fin_val_one] at this; simp at this

private theorem symplecticPairFlip_zero {m : ℕ} :
    Matrix.symplecticPairFlip (0 : Fin (2 * (m + 1))) = 1 := by
  ext; rw [Matrix.symplecticPairFlip_def, fin_val_one]; simp

private theorem symplecticPairFlip_one {m : ℕ} :
    Matrix.symplecticPairFlip (1 : Fin (2 * (m + 1))) = 0 :=
  (Matrix.symplecticPairFlip_eq_iff 1 0).mpr symplecticPairFlip_zero.symm

private theorem fin_ne_mk {m a : ℕ} {p : Fin m} {ha : a < m} (h : (p : ℕ) ≠ a) : p ≠ ⟨a, ha⟩ :=
  fun hp ↦ h (by simpa using congrArg Fin.val hp)

private theorem transvectionUnit_eq_symplecticElemUnit_fin_two {R : Type*} [CommRing R]
    {i j : Fin (2 * 1)} (hij : i ≠ j) (c : R) :
    TauCeti.transvectionUnit hij c = symplecticElemUnit hij c := by
  apply Units.ext
  have hflip : i = Matrix.symplecticPairFlip j := by
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.symplecticPairFlip_def]
  simp [TauCeti.coe_transvectionUnit_eq_one_add_single, coe_symplecticElemUnit,
    Matrix.symplecticElemMatrix_def, hflip]

private theorem elementarySubgroup_fin_two_le_symplecticElemSubgroup (R : Type*) [CommRing R] :
    TauCeti.elementarySubgroup (Fin (2 * 1)) R ≤ symplecticElemSubgroup 1 R := by
  rw [TauCeti.elementarySubgroup_le_iff]
  intro i j hij c
  rw [transvectionUnit_eq_symplecticElemUnit_fin_two]
  exact symplecticElemUnit_mem_symplecticElemSubgroup hij c

private theorem gl_row_isUnimodular {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (g : GL n R) (i : n) :
    Module.IsUnimodular R ((g : Matrix n n R) i) := by
  rw [← Matrix.isRightUnimodularRow_iff_isUnimodular, Matrix.isRightUnimodularRow_iff]
  refine ⟨fun j ↦ (↑g⁻¹ : Matrix n n R) j i, ?_⟩
  simpa [dotProduct, Matrix.mul_apply] using congrArg (fun M : Matrix n n R ↦ M i i) g.mul_inv

private theorem mem_symplecticElemSubgroup_one_of_mem_stdSymplecticSubgroup
    {R : Type*} [EuclideanDomain R] {g : GL (Fin (2 * 1)) R}
    (hg : g ∈ stdSymplecticSubgroup 1 R) :
    g ∈ symplecticElemSubgroup 1 R := by
  obtain ⟨β, hβ, hvec⟩ := Matrix.exists_elementary_vecMul_eq_single_of_euclideanDomain
    (by decide : 2 ≤ 2 * 1) (gl_row_isUnimodular g 0)
  have hβ_mem : β ∈ symplecticElemSubgroup 1 R :=
    elementarySubgroup_fin_two_le_symplecticElemSubgroup R hβ
  have hgβ_std : g * β ∈ stdSymplecticSubgroup 1 R :=
    mul_mem hg (symplecticElemSubgroup_le_stdSymplecticSubgroup 1 R hβ_mem)
  set M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R := ↑(g * β)
  have hdet : M.det = 1 := by
    simpa [M, val_det_apply] using
      congrArg Units.val (mem_stdSymplecticSubgroup_det_eq_one hgβ_std)
  have h00 : M 0 0 = 1 := by
    simpa [M, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hvec 0
  have h01 : M 0 1 = 0 := by
    simpa [M, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hvec 1
  have h11 : M 1 1 = 1 := by
    rw [Matrix.det_fin_two, h00, h01, one_mul, zero_mul, sub_zero] at hdet; exact hdet
  let h10 : (1 : Fin (2 * 1)) ≠ 0 := by decide
  have heq : g * β = symplecticElemUnit h10 (M 1 0) := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h00, h01, h11, coe_symplecticElemUnit,
      Matrix.symplecticElemMatrix_apply, Matrix.symplecticPairFlip_def]
  exact (mul_inv_cancel_right g β) ▸
    mul_mem (heq ▸ symplecticElemUnit_mem_symplecticElemSubgroup h10 _) (inv_mem hβ_mem)

private theorem symplecticElemUnit_long_mulVec {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin (2 * n)} (hij : i ≠ j) (hσ : i = Matrix.symplecticPairFlip j) (c : R)
    (v : Fin (2 * n) → R) (p : Fin (2 * n)) :
    (((symplecticElemUnit hij c : GL (Fin (2 * n)) R) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) p =
      if p = i then v i + c * v j else v p := by
  rw [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    ite_eq_left_iff.mpr (fun hn ↦ (hn hσ).elim), Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  by_cases hp : p = i
  · subst hp; simp
  · simp [hp, Ne.symm hp]

private theorem symplecticElemUnit_long_mulVec_self {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin (2 * n)} (hij : i ≠ j) (hσ : i = Matrix.symplecticPairFlip j) (c : R)
    (v : Fin (2 * n) → R) :
    (((symplecticElemUnit hij c : GL (Fin (2 * n)) R) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) i = v i + c * v j := by
  rw [symplecticElemUnit_long_mulVec hij hσ]; simp

private theorem symplecticElemUnit_long_mulVec_ne {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin (2 * n)} (hij : i ≠ j) (hσ : i = Matrix.symplecticPairFlip j) (c : R)
    (v : Fin (2 * n) → R) {p : Fin (2 * n)} (hp : p ≠ i) :
    (((symplecticElemUnit hij c : GL (Fin (2 * n)) R) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) p = v p := by
  rw [symplecticElemUnit_long_mulVec hij hσ]; simp [hp]

private theorem clear_pair_odd {n : ℕ} {R : Type*} [EuclideanDomain R] (r : Fin n) (x : R) :
    ∀ (w : Fin (2 * n) → R), w ⟨2 * (r : ℕ) + 1, by omega⟩ = x →
      ∃ u ∈ symplecticElemSubgroup n R,
        (((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w) ⟨2 * (r : ℕ) + 1, by omega⟩ = 0 ∧
        ∀ p : Fin (2 * n), p ≠ ⟨2 * (r : ℕ), by omega⟩ → p ≠ ⟨2 * (r : ℕ) + 1, by omega⟩ →
          ((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w) p = w p) := by
  let i : Fin (2 * n) := ⟨2 * (r : ℕ), by omega⟩
  let j : Fin (2 * n) := ⟨2 * (r : ℕ) + 1, by omega⟩
  have hij : i ≠ j := Fin.ne_of_val_ne (by dsimp [i, j]; omega)
  have hji : j ≠ i := hij.symm
  have hσij : i = Matrix.symplecticPairFlip j := by
    ext; rw [Matrix.symplecticPairFlip_def]; dsimp [i, j]; simp
  have hσji : j = Matrix.symplecticPairFlip i := by
    ext; rw [Matrix.symplecticPairFlip_def]; dsimp [i, j]; simp
  let P : R → Prop := fun y ↦ ∀ (w : Fin (2 * n) → R), w j = y →
    ∃ u ∈ symplecticElemSubgroup n R,
      (((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w) j = 0 ∧
        ∀ p : Fin (2 * n), p ≠ i → p ≠ j →
          ((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w) p = w p)
  change P x
  refine EuclideanDomain.r_wellFounded.induction x (C := P) fun y ih w hwj ↦ ?_
  by_cases hy : y = 0
  · exact ⟨1, one_mem _, by simp [hwj, hy], fun _ _ _ ↦ by simp⟩
  · let e₁ := symplecticElemUnit hij (-(w i / y))
    let W' := symplecticElemUnit hji (1 : R) * symplecticElemUnit hij (-1) *
      symplecticElemUnit hji 1
    let gStep := W' * e₁
    have hgStep_mem : gStep ∈ symplecticElemSubgroup n R := by
      refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_ <;>
        exact symplecticElemUnit_mem_symplecticElemSubgroup _ _
    let w₁ : Fin (2 * n) → R := (e₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w
    have hw₁i : w₁ i = w i % y := by
      dsimp only [w₁, e₁]; rw [symplecticElemUnit_long_mulVec_self hij hσij, hwj]
      linear_combination -(EuclideanDomain.div_add_mod (w i) y)
    have hw₁p : ∀ p, p ≠ i → p ≠ j → w₁ p = w p := fun p hpi _ ↦ by
      dsimp only [w₁, e₁]; rw [symplecticElemUnit_long_mulVec_ne hij hσij _ _ hpi]
    let w₂ : Fin (2 * n) → R := (W' : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w₁
    have hw₂_eq : w₂ = (gStep : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ w := by
      simp [w₂, w₁, gStep, Units.val_mul, ← Matrix.mulVec_mulVec]
    have hw₂j : w₂ j = w i % y := by
      dsimp only [w₂, W']; simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [symplecticElemUnit_long_mulVec_self hji hσji,
        symplecticElemUnit_long_mulVec_ne hij hσij _ _ hji,
        symplecticElemUnit_long_mulVec_self hij hσij,
        symplecticElemUnit_long_mulVec_self hji hσji,
        symplecticElemUnit_long_mulVec_ne hji hσji _ _ hij, ← hw₁i]
      have hw₁j : w₁ j = y := by
        dsimp only [w₁, e₁]; rw [symplecticElemUnit_long_mulVec_ne hij hσij _ _ hji, hwj]
      rw [hw₁j]; ring
    have hw₂p : ∀ p, p ≠ i → p ≠ j → w₂ p = w p := fun p hpi hpj ↦ by
      dsimp only [w₂, W']; simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [symplecticElemUnit_long_mulVec_ne hji hσji _ _ hpj,
        symplecticElemUnit_long_mulVec_ne hij hσij _ _ hpi,
        symplecticElemUnit_long_mulVec_ne hji hσji _ _ hpj]; exact hw₁p p hpi hpj
    obtain ⟨u', hu'_mem, hu'j, hu'p⟩ := ih (w₂ j) (hw₂j ▸ EuclideanDomain.mod_lt (w i) hy) w₂ rfl
    refine ⟨u' * gStep, mul_mem hu'_mem hgStep_mem, ?_, ?_⟩
    · simpa [Units.val_mul, ← Matrix.mulVec_mulVec, hw₂_eq] using hu'j
    · intro p hpi hpj
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hw₂_eq, hu'p p hpi hpj, hw₂p p hpi hpj]

private theorem clear_odd_prefix {n : ℕ} {R : Type*} [EuclideanDomain R] :
    ∀ k : ℕ, k ≤ n → ∀ v : Fin (2 * n) → R,
      ∃ u ∈ symplecticElemSubgroup n R,
        (∀ p : Fin (2 * n), (p : ℕ) < 2 * k → (p : ℕ) % 2 = 1 →
          ((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) p = 0) ∧
        (∀ p : Fin (2 * n), 2 * k ≤ (p : ℕ) →
          ((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) p = v p) := by
  intro k; induction k with
  | zero => intro _ v; exact ⟨1, one_mem _, fun p hp _ ↦ by omega, fun p _ ↦ by simp⟩
  | succ k ih =>
    intro hk v
    obtain ⟨u₁, hu₁_mem, hu₁_odd, hu₁_tail⟩ := ih (by omega) v
    let v₁ : Fin (2 * n) → R := (u₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v
    let r : Fin n := ⟨k, by omega⟩
    obtain ⟨u₂, hu₂_mem, hu₂_odd, hu₂_keep⟩ :=
      clear_pair_odd r (v₁ ⟨2 * (r : ℕ) + 1, by omega⟩) v₁ rfl
    refine ⟨u₂ * u₁, mul_mem hu₂_mem hu₁_mem, ?_, ?_⟩
    · intro p hp hpar; rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      by_cases hpk : (p : ℕ) < 2 * k
      · exact (hu₂_keep p (fin_ne_mk (by dsimp [r]; omega))
          (fin_ne_mk (by dsimp [r]; omega))).trans (hu₁_odd p hpk hpar)
      · have hpj : p = ⟨2 * (r : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hpj]; exact hu₂_odd
    · intro p hp; rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      exact (hu₂_keep p (fin_ne_mk (by dsimp [r]; omega))
        (fin_ne_mk (by dsimp [r]; omega))).trans (hu₁_tail p (by omega))

private theorem exists_symplecticElem_mulVec_odd_zero {n : ℕ} {R : Type*} [EuclideanDomain R]
    (v : Fin (2 * n) → R) :
    ∃ u ∈ symplecticElemSubgroup n R,
      ∀ r : Fin n,
        ((u : Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) ⟨2 * (r : ℕ) + 1, by omega⟩ = 0 := by
  obtain ⟨u, hu_mem, hu_odd, _⟩ := clear_odd_prefix n le_rfl v
  exact ⟨u, hu_mem, fun r ↦ hu_odd ⟨2 * (r : ℕ) + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩

private def hyperbolicLiftGL (n : ℕ) (R : Type*) [CommRing R] :
    GL (Fin n) R →* GL (Fin (2 * n)) R :=
  (Equiv.reindexGL (Matrix.symplecticInterleaveEquiv n) R).toMonoidHom.comp
    (TauCeti.fromBlocksGL.comp (inverseTranspose.toMonoidHom.prod (MonoidHom.id (GL (Fin n) R))))

private theorem coe_hyperbolicLiftGL_apply (n : ℕ) (R : Type*) [CommRing R] (γ : GL (Fin n) R)
    (pi pj : Fin n ⊕ Fin n) :
    ((hyperbolicLiftGL n R γ : GL (Fin (2 * n)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
        (Matrix.symplecticInterleaveEquiv n pi) (Matrix.symplecticInterleaveEquiv n pj) =
      Matrix.fromBlocks ((inverseTranspose γ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 0
        (γ : Matrix (Fin n) (Fin n) R) pi pj := by
  simp [hyperbolicLiftGL, Equiv.coe_reindexGL, Matrix.submatrix_apply]

private theorem hyperbolicLiftGL_transvectionUnit {n : ℕ} {R : Type*} [CommRing R]
    {r s : Fin n} (hrs : r ≠ s) (c : R) :
    hyperbolicLiftGL n R (TauCeti.transvectionUnit hrs c) =
      symplecticElemUnit
        ((Matrix.symplecticInterleaveEquiv n).injective.ne (Sum.inr_injective.ne hrs)) c := by
  apply Units.ext; ext p q
  obtain ⟨pi, rfl⟩ := (Matrix.symplecticInterleaveEquiv n).surjective p
  obtain ⟨pj, rfl⟩ := (Matrix.symplecticInterleaveEquiv n).surjective q
  have hflip_inr (a : Fin n) :
      Matrix.symplecticPairFlip (Matrix.symplecticInterleaveEquiv n (Sum.inr a)) =
        Matrix.symplecticInterleaveEquiv n (Sum.inl a) := by
    ext; simp [Matrix.symplecticPairFlip_def]
  have hsign : Matrix.symplecticSign R (Matrix.symplecticInterleaveEquiv n (Sum.inr r))
      (Matrix.symplecticInterleaveEquiv n (Sum.inr s)) = 1 := by
    rw [Matrix.symplecticSign_def, Matrix.symplecticInterleaveEquiv_inr,
      Matrix.symplecticInterleaveEquiv_inr,
      show 2 * (r : ℕ) + 2 * (s : ℕ) = 2 * ((r : ℕ) + (s : ℕ)) by omega, pow_mul]; norm_num
  have hnotflip : Matrix.symplecticInterleaveEquiv n (Sum.inr r) ≠
      Matrix.symplecticPairFlip (Matrix.symplecticInterleaveEquiv n (Sum.inr s)) := by
    rw [hflip_inr]; exact (Matrix.symplecticInterleaveEquiv n).injective.ne Sum.inr_ne_inl
  rw [coe_hyperbolicLiftGL_apply, TauCeti.inverseTranspose_transvectionUnit,
    TauCeti.coe_transvectionUnit_eq_one_add_single, TauCeti.coe_transvectionUnit_eq_one_add_single,
    coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    ite_eq_right_iff.mpr (fun h ↦ (hnotflip h).elim), hflip_inr, hflip_inr, hsign, one_mul]
  rcases pi with a | a <;> rcases pj with b | b <;>
    (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, (Matrix.symplecticInterleaveEquiv n).injective.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, sub_eq_add_neg];
      split_ifs <;> first | contradiction | ring)

private theorem hyperbolicLiftGL_mem_symplecticElemSubgroup {n : ℕ} {R : Type*} [CommRing R]
    {γ : GL (Fin n) R} (hγ : γ ∈ TauCeti.elementarySubgroup (Fin n) R) :
    hyperbolicLiftGL n R γ ∈ symplecticElemSubgroup n R := by
  have hle : TauCeti.elementarySubgroup (Fin n) R ≤
      (symplecticElemSubgroup n R).comap (hyperbolicLiftGL n R) := by
    rw [TauCeti.elementarySubgroup_le_iff]; intro r s hrs c
    rw [Subgroup.mem_comap, hyperbolicLiftGL_transvectionUnit]
    exact symplecticElemUnit_mem_symplecticElemSubgroup _ c
  exact hle hγ

private theorem hyperbolicLiftGL_mulVec_of_odd_zero {n : ℕ} {R : Type*} [CommRing R]
    (γ : GL (Fin n) R) {v : Fin (2 * n) → R}
    (hv : ∀ r : Fin n, v ⟨2 * (r : ℕ) + 1, by omega⟩ = 0) :
    let a : Fin n → R := fun r ↦ v ⟨2 * (r : ℕ), by omega⟩
    (∀ r : Fin n, (((hyperbolicLiftGL n R γ : GL (Fin (2 * n)) R) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) ⟨2 * (r : ℕ) + 1, by omega⟩ = 0) ∧
    (∀ r : Fin n, (((hyperbolicLiftGL n R γ : GL (Fin (2 * n)) R) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) ⟨2 * (r : ℕ), by omega⟩ =
        ((γ : Matrix (Fin n) (Fin n) R) *ᵥ a) r) := by
  intro a
  have hsum (pi : Fin n ⊕ Fin n) :
      (((hyperbolicLiftGL n R γ : GL (Fin (2 * n)) R) :
          Matrix (Fin (2 * n)) (Fin (2 * n)) R) *ᵥ v) (Matrix.symplecticInterleaveEquiv n pi) =
        ∑ pj : Fin n ⊕ Fin n,
          Matrix.fromBlocks ((inverseTranspose γ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 0
            (γ : Matrix (Fin n) (Fin n) R) pi pj * v (Matrix.symplecticInterleaveEquiv n pj) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Matrix.symplecticInterleaveEquiv n)]
    exact Finset.sum_congr rfl fun pj _ ↦ by rw [coe_hyperbolicLiftGL_apply]
  constructor
  · intro r
    rw [← Matrix.symplecticInterleaveEquiv_inl, hsum, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun b _ ↦ by rw [Matrix.symplecticInterleaveEquiv_inl, hv b, mul_zero],
      Finset.sum_eq_zero fun b _ ↦ by simp, add_zero]
  · intro r
    rw [← Matrix.symplecticInterleaveEquiv_inr, hsum, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun b _ ↦ by simp, zero_add, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [a]

private theorem exists_symplecticElem_mul_col_zero_eq_single {m : ℕ} (hm : 1 ≤ m)
    {R : Type*} [EuclideanDomain R] (g : GL (Fin (2 * (m + 1))) R) :
    ∃ u ∈ symplecticElemSubgroup (m + 1) R,
      ∀ i : Fin (2 * (m + 1)),
        ((u * g : GL (Fin (2 * (m + 1))) R) :
          Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 = if i = 0 then 1 else 0 := by
  let col0 : Fin (2 * (m + 1)) → R :=
    fun i ↦ (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0
  obtain ⟨u₁, hu₁_mem, hu₁_odd⟩ := exists_symplecticElem_mulVec_odd_zero col0
  let v₁ : Fin (2 * (m + 1)) → R :=
    (u₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *ᵥ col0
  have hv₁_col (i : Fin (2 * (m + 1))) : ((u₁ * g : GL (Fin (2 * (m + 1))) R) :
      Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 = v₁ i := by
    simp [v₁, col0, Units.val_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hv₁_unim : Matrix.IsRightUnimodularRow R v₁ := by
    rw [Matrix.isRightUnimodularRow_iff]
    refine ⟨fun i ↦ ((↑(u₁ * g)⁻¹ : GL (Fin (2 * (m + 1))) R) :
      Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 i, ?_⟩
    have hinv := congrArg (fun M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R ↦ M 0 0)
      (u₁ * g).inv_mul
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hinv
    simpa [dotProduct, hv₁_col, mul_comm] using hinv
  let a : Fin (m + 1) → R := fun r ↦ v₁ ⟨2 * (r : ℕ), by omega⟩
  have ha_unim : Module.IsUnimodular R a := by
    rw [← Matrix.isRightUnimodularRow_iff_isUnimodular, Matrix.isRightUnimodularRow_iff]
    rw [Matrix.isRightUnimodularRow_iff] at hv₁_unim; obtain ⟨w, hw⟩ := hv₁_unim
    refine ⟨fun r ↦ w ⟨2 * (r : ℕ), by omega⟩, ?_⟩
    have hodd_sum : (∑ r : Fin (m + 1),
        v₁ (Matrix.symplecticInterleaveEquiv (m + 1) (Sum.inl r)) *
        w (Matrix.symplecticInterleaveEquiv (m + 1) (Sum.inl r))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        dsimp only [v₁]; rw [Matrix.symplecticInterleaveEquiv_inl, hu₁_odd r, zero_mul]
    rw [dotProduct, ← hw, dotProduct, ← Equiv.sum_comp (Matrix.symplecticInterleaveEquiv (m + 1)),
      Fintype.sum_sum_type, hodd_sum, zero_add]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [a]
  obtain ⟨β, hβ_mem, hvec⟩ :=
    Matrix.exists_elementary_vecMul_eq_single_of_euclideanDomain (by omega : 2 ≤ m + 1) ha_unim
  let γ : GL (Fin (m + 1)) R := (transposeMulEquiv (Fin (m + 1)) β).unop
  have hγ_mulVec : (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *ᵥ a = Pi.single 0 1 := by
    rw [coe_unop_transposeMulEquiv (Fin (m + 1)) β, Matrix.mulVec_transpose]; exact hvec
  let u₂ := hyperbolicLiftGL (m + 1) R γ
  have hu₂_mem : u₂ ∈ symplecticElemSubgroup (m + 1) R :=
    hyperbolicLiftGL_mem_symplecticElemSubgroup (transpose_mem_elementarySubgroup hβ_mem)
  obtain ⟨hodd₂, heven₂⟩ := hyperbolicLiftGL_mulVec_of_odd_zero γ hu₁_odd
  refine ⟨u₂ * u₁, mul_mem hu₂_mem hu₁_mem, fun i ↦ ?_⟩
  have hcol_eq : ((u₂ * u₁ * g : GL (Fin (2 * (m + 1))) R) :
      Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
      ((u₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *ᵥ v₁) i := by
    rw [mul_assoc, Units.val_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hv₁_col k]
  rw [hcol_eq]
  obtain ⟨pi, rfl⟩ := (Matrix.symplecticInterleaveEquiv (m + 1)).surjective i
  rcases pi with r | r
  · rw [Matrix.symplecticInterleaveEquiv_inl, hodd₂ r]
    have hne : (⟨2 * (r : ℕ) + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ 0 :=
      Fin.ne_of_val_ne (by simp)
    simp [hne]
  · rw [Matrix.symplecticInterleaveEquiv_inr, heven₂ r, hγ_mulVec]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hne : (⟨2 * (r : ℕ), by omega⟩ : Fin (2 * (m + 1))) ≠ 0 :=
        Fin.ne_of_val_ne (by simp [hr0])
      simp [hr0, hne]

private theorem mul_symplecticElemUnit_zero_of_two_le {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) {j₀ : Fin (2 * (m + 1))}
    (hj₀ : 2 ≤ (j₀ : ℕ)) (c : R) (p q : Fin (2 * (m + 1))) :
    (A * (symplecticElemUnit
        (Fin.ne_of_val_ne (by simp; omega) : (0 : Fin (2 * (m + 1))) ≠ j₀) c :
        Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)) p q =
      A p q + (if q = j₀ then A p 0 * c else 0) -
        if q = 1 then A p (Matrix.symplecticPairFlip j₀) * (Matrix.symplecticSign R 0 j₀ * c)
        else 0 := by
  have hnotflip : (0 : Fin (2 * (m + 1))) ≠ Matrix.symplecticPairFlip j₀ := by
    intro h; have hval := congrArg Fin.val ((Matrix.symplecticPairFlip_eq_iff 0 j₀).mpr h)
    rw [symplecticPairFlip_zero, fin_val_one] at hval; omega
  rw [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    ite_eq_right_iff.mpr (fun h ↦ (hnotflip h).elim), Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply]
  have hs1 : (A * Matrix.single (0 : Fin (2 * (m + 1))) j₀ c) p q =
      if q = j₀ then A p 0 * c else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp [Matrix.single_apply, eq_comm]
  have hs2 : (A * Matrix.single (Matrix.symplecticPairFlip j₀)
      (Matrix.symplecticPairFlip (0 : Fin (2 * (m + 1))))
      (Matrix.symplecticSign R 0 j₀ * c)) p q =
      if q = 1 then A p (Matrix.symplecticPairFlip j₀) * (Matrix.symplecticSign R 0 j₀ * c)
      else 0 := by
    rw [symplecticPairFlip_zero, Matrix.mul_apply,
      Finset.sum_eq_single (Matrix.symplecticPairFlip j₀) (fun k _ hk ↦ by simp [hk.symm])
        (by simp)]
    simp [Matrix.single_apply, eq_comm]
  rw [hs1, hs2]

private theorem clear_row_zero_tail {m : ℕ} {R : Type*} [CommRing R]
    (A : GL (Fin (2 * (m + 1))) R)
    (hcol : ∀ i, (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
      if i = 0 then 1 else 0) :
    ∀ t : ℕ, 2 + t ≤ 2 * (m + 1) →
      ∃ v ∈ symplecticElemSubgroup (m + 1) R,
        (∀ i, ((A * v : GL (Fin (2 * (m + 1))) R) :
          Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 = if i = 0 then 1 else 0) ∧
        (∀ j : Fin (2 * (m + 1)), 2 ≤ (j : ℕ) → (j : ℕ) < 2 + t →
          ((A * v : GL (Fin (2 * (m + 1))) R) :
            Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 j = 0) := by
  intro t; induction t with
  | zero => intro _; exact ⟨1, one_mem _, by simpa using hcol, fun j hj hlt ↦ by omega⟩
  | succ t ih =>
    intro ht; obtain ⟨v₁, hv₁_mem, hv₁_col, hv₁_row⟩ := ih (by omega)
    let B : GL (Fin (2 * (m + 1))) R := A * v₁
    have hB_col (i) : (B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
      if i = 0 then 1 else 0 := hv₁_col i
    have hB_row (j : Fin (2 * (m + 1))) (h1 : 2 ≤ (j : ℕ)) (h2 : (j : ℕ) < 2 + t) :
      (B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 j = 0 := hv₁_row j h1 h2
    let j₀ : Fin (2 * (m + 1)) := ⟨2 + t, by omega⟩
    have hj₀_ge : 2 ≤ (j₀ : ℕ) := by dsimp [j₀]; omega
    have h0j₀ : (0 : Fin (2 * (m + 1))) ≠ j₀ := Fin.ne_of_val_ne (by dsimp [j₀]; omega)
    let e := symplecticElemUnit h0j₀
      (-((B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 j₀))
    refine ⟨v₁ * e,
      mul_mem hv₁_mem (symplecticElemUnit_mem_symplecticElemSubgroup h0j₀ _), ?_, ?_⟩
    · intro i; rw [← mul_assoc]
      change ((B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *
        (e : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)) i 0 = if i = 0 then 1 else 0
      rw [mul_symplecticElemUnit_zero_of_two_le _ hj₀_ge]; simp [h0j₀, hB_col i]
    · intro j hj_ge hj_lt; rw [← mul_assoc]
      change ((B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *
        (e : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)) 0 j = 0
      rw [mul_symplecticElemUnit_zero_of_two_le _ hj₀_ge]
      have hj_ne_1 : j ≠ 1 := fun h ↦ by
        have := congrArg Fin.val h; rw [fin_val_one] at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj_ne_1 h).elim), sub_zero]
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        have hB00 : (B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 0 = 1 := by
          simpa using hB_col 0
        simp [hB00]
      · simp [hjj₀, hB_row j hj_ge
          (by have : (j : ℕ) ≠ 2 + t := fun h ↦ hjj₀ (Fin.ext h); omega)]

private theorem exists_mul_symplecticElem_col0_row0_eq_single {m : ℕ} {R : Type*} [CommRing R]
    (g₁ : GL (Fin (2 * (m + 1))) R)
    (hcol : ∀ i, (g₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
      if i = 0 then 1 else 0) :
    ∃ v ∈ symplecticElemSubgroup (m + 1) R,
      (∀ i, ((g₁ * v : GL (Fin (2 * (m + 1))) R) :
        Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 = if i = 0 then 1 else 0) ∧
      (∀ j, ((g₁ * v : GL (Fin (2 * (m + 1))) R) :
        Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 j = if j = 0 then 1 else 0) := by
  obtain ⟨v₀, hv₀_mem, hv₀_col, hv₀_tail⟩ := clear_row_zero_tail g₁ hcol (2 * m) (by omega)
  let g₂ := g₁ * v₀
  have hg₂_col (i) : (g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
    if i = 0 then 1 else 0 := hv₀_col i
  let e := symplecticElemUnit (fin_zero_ne_one (m := m))
    (-((g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 1))
  have he_mat : (e : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) =
      1 + Matrix.single 0 1 (-((g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 1)) := by
    rw [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
      ite_eq_left_iff.mpr (fun hn ↦ (hn (symplecticPairFlip_one (m := m)).symm).elim)]
  have hmul_entry (p q : Fin (2 * (m + 1))) :
      ((g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *
        (e : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)) p q =
        (g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) p q +
          if q = 1 then (g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) p 0 *
            (-((g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 1)) else 0 := by
    rw [he_mat, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp [Matrix.single_apply, eq_comm]
  refine ⟨v₀ * e, mul_mem hv₀_mem (symplecticElemUnit_mem_symplecticElemSubgroup _ _), ?_, ?_⟩
  · intro i; rw [← mul_assoc]
    change ((g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *
      (e : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)) i 0 = if i = 0 then 1 else 0
    rw [hmul_entry, ite_eq_right_iff.mpr (fun h ↦ (fin_zero_ne_one h).elim), add_zero]
    exact hg₂_col i
  · intro j; rw [← mul_assoc]
    change ((g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) *
      (e : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)) 0 j = if j = 0 then 1 else 0
    rw [hmul_entry]
    have hg₂00 : (g₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 0 = 1 := by
      simpa using hg₂_col 0
    by_cases hj0 : j = 0
    · subst hj0; simp [hg₂00]
    · by_cases hj1 : j = 1
      · subst hj1; simp [hg₂00, fin_zero_ne_one.symm]
      · have hj_ge : 2 ≤ (j : ℕ) := by
          have hne0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hne1 : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext (by rw [fin_val_one]; exact h))
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hj1 h).elim), add_zero, hv₀_tail j hj_ge (by omega)]
        simp [hj0]

private theorem symplecticBlockDiag_zero_apply {m : ℕ} (R : Type*) [Ring R]
    (k : Fin (2 * (m + 1))) :
    Matrix.symplecticBlockDiag (m + 1) R 0 k = if k = 1 then 1 else 0 := by
  rw [Matrix.symplecticBlockDiag_apply_eq_ite, symplecticPairFlip_zero]; simp

private theorem row1_col1_of_col0_row0 {m : ℕ} {R : Type*} [CommRing R]
    {g : GL (Fin (2 * (m + 1))) R} (hg : g ∈ stdSymplecticSubgroup (m + 1) R)
    (hcol0 : ∀ i, (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
      if i = 0 then 1 else 0)
    (hrow0 : ∀ j, (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 j =
      if j = 0 then 1 else 0) :
    (∀ j, (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 1 j = if j = 1 then 1 else 0) ∧
      (∀ i, (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 1 =
        if i = 1 then 1 else 0) := by
  set J := Matrix.symplecticBlockDiag (m + 1) R
  set G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := ↑g
  have hJ0 (k : Fin (2 * (m + 1))) : J 0 k = if k = 1 then 1 else 0 :=
    symplecticBlockDiag_zero_apply R k
  have hgJ : Gᵀ * J * G = J := mem_stdSymplecticSubgroup_iff.mp hg
  have hJ_unit : IsUnit J.det := by rw [Matrix.det_symplecticBlockDiag]; exact isUnit_one
  have hJ_inv : J⁻¹ = -J :=
    Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, Matrix.symplecticBlockDiag_mul_self, neg_neg])
  have hgJt : G * J * Gᵀ = J := by
    have hg' : g ∈ formPreservingSubgroup J := by rwa [← stdSymplecticSubgroup_def]
    have hmul := formPreservingSubgroup_mul_transpose hJ_unit hg'
    rw [hJ_inv, Matrix.mul_neg, Matrix.neg_mul] at hmul; exact neg_inj.mp hmul
  constructor
  · intro j
    have he := congrArg (fun M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R ↦ M 0 j) hgJ
    have hL (k) : (Gᵀ * J) 0 k = J 0 k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [G, hcol0 i, hi])
        (by simp)]
      simp [G, hcol0 0]
    rw [Matrix.mul_apply] at he; simp_rw [hL, hJ0] at he; simpa [eq_comm] using he
  · intro i
    have he := congrArg (fun M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R ↦ M 0 i) hgJt
    have hL (l) : (G * J) 0 l = J 0 l := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [G, hrow0 k, hk])
        (by simp)]
      simp [G, hrow0 0]
    rw [Matrix.mul_apply] at he; simp_rw [hL, hJ0] at he; simpa [eq_comm] using he

private theorem eq_symplecticBlockTwoLeft_of_rows_cols {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)
    (hcol0 : ∀ i, M i 0 = if i = 0 then 1 else 0)
    (hrow0 : ∀ j, M 0 j = if j = 0 then 1 else 0)
    (hcol1 : ∀ i, M i 1 = if i = 1 then 1 else 0)
    (hrow1 : ∀ j, M 1 j = if j = 1 then 1 else 0) :
    Matrix.symplecticBlockTwoLeft
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) = M := by
  ext p q; induction p using Fin.cases with
  | zero => induction q using Fin.cases with
    | zero => simpa using (hrow0 0).symm
    | succ q1 =>
      simpa [Matrix.symplecticBlockTwoLeft_zero_succ, Fin.succ_ne_zero] using (hrow0 q1.succ).symm
  | succ p1 => induction p1 using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one]; induction q using Fin.cases with
      | zero =>
        rw [← Fin.succ_zero_eq_one, Matrix.symplecticBlockTwoLeft_succ_zero]
        simpa [fin_zero_ne_one.symm] using (hcol0 1).symm
      | succ q1 => induction q1 using Fin.cases with
        | zero => rw [Fin.succ_zero_eq_one]; simpa using (hrow1 1).symm
        | succ q' =>
          simpa [Matrix.symplecticBlockTwoLeft_one_succ_succ, fin_succ_succ_ne_one q'] using
            (hrow1 q'.succ.succ).symm
    | succ p' => induction q using Fin.cases with
      | zero =>
        simpa [Matrix.symplecticBlockTwoLeft_succ_zero, Fin.succ_ne_zero] using
          (hcol0 p'.succ.succ).symm
      | succ q1 => induction q1 using Fin.cases with
        | zero =>
          rw [Fin.succ_zero_eq_one]
          simpa [Matrix.symplecticBlockTwoLeft_succ_succ_one, fin_succ_succ_ne_one p'] using
            (hcol1 p'.succ.succ).symm
        | succ q' => simp [Matrix.symplecticBlockTwoLeft_succ_succ]

private theorem symplecticBlockDiag_succ_succ_eq (m : ℕ) (R : Type*) [Ring R]
    (i j : Fin (2 * m)) :
    Matrix.symplecticBlockDiag (m + 1) R i.succ.succ j.succ.succ =
      Matrix.symplecticBlockDiag m R i j := by
  have hflip : Matrix.symplecticPairFlip (m := m + 1) i.succ.succ =
      (Matrix.symplecticPairFlip i).succ.succ := by
    ext; rw [Matrix.symplecticPairFlip_def, Matrix.symplecticPairFlip_def]
    dsimp only [Fin.val_succ]
    have hmod : ((i : ℕ) + 1 + 1) % 2 = (i : ℕ) % 2 := by omega
    simp only [hmod]; split_ifs <;> omega
  rw [Matrix.symplecticBlockDiag_apply_eq_ite, Matrix.symplecticBlockDiag_apply_eq_ite, hflip]
  have hiff : (j.succ.succ : Fin (2 * (m + 1))) = (Matrix.symplecticPairFlip i).succ.succ ↔
      j = Matrix.symplecticPairFlip i := by simp [Fin.ext_iff]
  have hpow : (-1 : R) ^ ((i.succ.succ : Fin (2 * (m + 1))) : ℕ) = (-1 : R) ^ (i : ℕ) := by
    rw [show ((i.succ.succ : Fin (2 * (m + 1))) : ℕ) = (i : ℕ) + 2 * 1 by
      simp [Fin.val_succ], pow_add, pow_mul]; norm_num
  simp only [hiff, hpow]

private theorem inv_col_eq_ite {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g : GL n R) (k : n) (hcol : ∀ i, (g : Matrix n n R) i k = if i = k then 1 else 0) (i : n) :
    (↑g⁻¹ : Matrix n n R) i k = if i = k then 1 else 0 := by
  have he := congrArg (fun M : Matrix n n R ↦ M i k) g.inv_mul
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun r _ hr ↦ by simp [hcol r, hr])
    (by simp)] at he
  simpa [Matrix.one_apply, hcol k] using he

private theorem inv_row_eq_ite {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g : GL n R) (k : n) (hrow : ∀ j, (g : Matrix n n R) k j = if j = k then 1 else 0) (j : n) :
    (↑g⁻¹ : Matrix n n R) k j = if j = k then 1 else 0 := by
  have he := congrArg (fun M : Matrix n n R ↦ M k j) g.mul_inv
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun r _ hr ↦ by simp [hrow r, hr])
    (by simp)] at he
  simpa [Matrix.one_apply, hrow k, eq_comm] using he

private theorem sum_fin_two_mul_succ_eq {α : Type*} [AddCommMonoid α] {m : ℕ}
    (f : Fin (2 * (m + 1)) → α) :
    (∑ j, f j) = f 0 + f 1 + ∑ j : Fin (2 * m), f j.succ.succ := by
  change (∑ j : Fin ((2 * m + 1) + 1), f j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]; exact (add_assoc _ _ _).symm

private theorem extract_blockTwoLeftGL {m : ℕ} {R : Type*} [CommRing R]
    (g : GL (Fin (2 * (m + 1))) R) (hg : g ∈ stdSymplecticSubgroup (m + 1) R)
    (hcol0 : ∀ i, (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) i 0 =
      if i = 0 then 1 else 0)
    (hrow0 : ∀ j, (g : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) 0 j =
      if j = 0 then 1 else 0) :
    ∃ h : GL (Fin (2 * m)) R, blockTwoLeftGL m h = g ∧ h ∈ stdSymplecticSubgroup m R := by
  obtain ⟨hrow1, hcol1⟩ := row1_col1_of_col0_row0 hg hcol0 hrow0
  set G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := ↑g
  set Ginv : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := ↑g⁻¹
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    G.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    Ginv.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
  have hA : Matrix.symplecticBlockTwoLeft A = G :=
    eq_symplecticBlockTwoLeft_of_rows_cols G hcol0 hrow0 hcol1 hrow1
  have hB : Matrix.symplecticBlockTwoLeft B = Ginv :=
    eq_symplecticBlockTwoLeft_of_rows_cols Ginv (inv_col_eq_ite g 0 hcol0)
      (inv_row_eq_ite g 0 hrow0) (inv_col_eq_ite g 1 hcol1) (inv_row_eq_ite g 1 hrow1)
  have hAB : A * B = 1 := Matrix.symplecticBlockTwoLeft_injective <| by
    rw [Matrix.symplecticBlockTwoLeft_mul, hA, hB, Matrix.symplecticBlockTwoLeft_one]
    exact g.mul_inv
  have hBA : B * A = 1 := Matrix.symplecticBlockTwoLeft_injective <| by
    rw [Matrix.symplecticBlockTwoLeft_mul, hB, hA, Matrix.symplecticBlockTwoLeft_one]
    exact g.inv_mul
  let h : GL (Fin (2 * m)) R := ⟨A, B, hAB, hBA⟩
  refine ⟨h, Units.ext <| by rw [coe_blockTwoLeftGL]; exact hA, ?_⟩
  rw [mem_stdSymplecticSubgroup_iff]; ext i j
  have hsymp := congrArg
    (fun M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R ↦ M i.succ.succ j.succ.succ)
    (mem_stdSymplecticSubgroup_iff.mp hg)
  change (Gᵀ * Matrix.symplecticBlockDiag (m + 1) R * G) i.succ.succ j.succ.succ =
    Matrix.symplecticBlockDiag (m + 1) R i.succ.succ j.succ.succ at hsymp
  have h0k (k : Fin (2 * m)) : G 0 k.succ.succ = 0 := by
    simpa [G, Fin.succ_ne_zero] using hrow0 k.succ.succ
  have h1k (k : Fin (2 * m)) : G 1 k.succ.succ = 0 := by
    simpa [G, fin_succ_succ_ne_one k] using hrow1 k.succ.succ
  rw [Matrix.mul_apply, sum_fin_two_mul_succ_eq] at hsymp
  simp only [h0k j, h1k j, mul_zero, add_zero, zero_add] at hsymp
  have hL (l : Fin (2 * m)) :
      (Gᵀ * Matrix.symplecticBlockDiag (m + 1) R) i.succ.succ l.succ.succ =
        (Aᵀ * Matrix.symplecticBlockDiag m R) i l := by
    rw [Matrix.mul_apply, sum_fin_two_mul_succ_eq]
    simp only [Matrix.transpose_apply, h0k i, h1k i, zero_mul, add_zero, zero_add,
      symplecticBlockDiag_succ_succ_eq, Matrix.mul_apply, A, Matrix.submatrix_apply,
      Function.comp_apply]
  simp_rw [hL, symplecticBlockDiag_succ_succ_eq] at hsymp
  simpa [Matrix.mul_apply, h, A, Matrix.submatrix_apply, Function.comp_apply] using hsymp

private theorem stdSymplecticSubgroup_le_symplecticElemSubgroup_of_euclideanDomain :
    ∀ (m : ℕ) (R : Type*) [EuclideanDomain R],
      stdSymplecticSubgroup m R ≤ symplecticElemSubgroup m R := by
  intro m; induction m with
  | zero =>
    intro R _ g _
    have : Subsingleton (GL (Fin (2 * 0)) R) :=
      ⟨fun a b ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    rw [Subsingleton.elim g 1]; exact one_mem _
  | succ m ih =>
    intro R _ g hg
    rcases m with _ | m
    · exact mem_symplecticElemSubgroup_one_of_mem_stdSymplecticSubgroup hg
    · obtain ⟨u, hu_mem, hu_col⟩ := exists_symplecticElem_mul_col_zero_eq_single (by omega) g
      have hg₁_std : u * g ∈ stdSymplecticSubgroup (m + 1 + 1) R :=
        mul_mem (symplecticElemSubgroup_le_stdSymplecticSubgroup _ _ hu_mem) hg
      obtain ⟨v, hv_mem, hcol0, hrow0⟩ :=
        exists_mul_symplecticElem_col0_row0_eq_single (u * g) hu_col
      have hg₃_std : u * g * v ∈ stdSymplecticSubgroup (m + 1 + 1) R :=
        mul_mem hg₁_std (symplecticElemSubgroup_le_stdSymplecticSubgroup _ _ hv_mem)
      obtain ⟨h, hblk, hh_std⟩ := extract_blockTwoLeftGL (u * g * v) hg₃_std hcol0 hrow0
      have hg₃_mem : u * g * v ∈ symplecticElemSubgroup (m + 1 + 1) R :=
        hblk ▸ blockTwoLeftGL_mem_symplecticElemSubgroup (ih R hh_std)
      have hg_eq : g = u⁻¹ * (u * g * v) * v⁻¹ := by simp [mul_assoc]
      exact hg_eq ▸ mul_mem (mul_mem (inv_mem hu_mem) hg₃_mem) (inv_mem hv_mem)

/-- **Kopeiko's Euclidean generation lemma:** over any commutative Euclidean domain `R` and in any
rank `m : ℕ`, the standard block-diagonal symplectic group `stdSymplecticSubgroup m R` equals the
elementary symplectic subgroup `symplecticElemSubgroup m R`. -/
theorem stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain
    (m : ℕ) (R : Type*) [EuclideanDomain R] :
    stdSymplecticSubgroup m R = symplecticElemSubgroup m R :=
  le_antisymm (stdSymplecticSubgroup_le_symplecticElemSubgroup_of_euclideanDomain m R)
    (symplecticElemSubgroup_le_stdSymplecticSubgroup m R)

/-- Symmetric form of Kopeiko's Euclidean generation lemma: over any commutative Euclidean domain
`R`, `symplecticElemSubgroup m R = stdSymplecticSubgroup m R`. -/
theorem symplecticElemSubgroup_eq_stdSymplecticSubgroup_of_euclideanDomain
    (m : ℕ) (R : Type*) [EuclideanDomain R] :
    symplecticElemSubgroup m R = stdSymplecticSubgroup m R :=
  (stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain m R).symm

/-- Membership equivalence for Kopeiko's lemma over any commutative Euclidean domain `R`. -/
theorem mem_stdSymplecticSubgroup_iff_mem_symplecticElemSubgroup
    {m : ℕ} {R : Type*} [EuclideanDomain R] {g : GL (Fin (2 * m)) R} :
    g ∈ stdSymplecticSubgroup m R ↔ g ∈ symplecticElemSubgroup m R := by
  rw [stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain]

/-! ### Positive and negative witnesses -/

/-- Positive polynomial witness: there exists a nontrivial element in
`symplecticElemSubgroup 2 (Polynomial ℚ)`. -/
theorem exists_mem_symplecticElemSubgroup_rat_poly_ne_one :
    ∃ g ∈ symplecticElemSubgroup 2 (Polynomial ℚ), g ≠ 1 := by
  let g₀ : GL (Fin (2 * 1)) (Polynomial ℚ) :=
    ⟨!![1, Polynomial.X; 0, 1], !![1, -Polynomial.X; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hg₀_std : g₀ ∈ stdSymplecticSubgroup 1 (Polynomial ℚ) := by
    rw [mem_stdSymplecticSubgroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g₀, Matrix.mul_apply, Matrix.symplecticBlockDiag_apply]
  let g : GL (Fin (2 * 2)) (Polynomial ℚ) := blockTwoLeftGL 1 g₀
  refine ⟨g, mem_stdSymplecticSubgroup_iff_mem_symplecticElemSubgroup.mp
      (blockTwoLeftGL_mem_stdSymplecticSubgroup hg₀_std), fun h ↦ ?_⟩
  have h23 := congrArg (fun M : GL (Fin (2 * 2)) (Polynomial ℚ) ↦
    (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Polynomial ℚ))
      (0 : Fin (2 * 1)).succ.succ (1 : Fin (2 * 1)).succ.succ) h
  simp only [g, coe_blockTwoLeftGL, Matrix.symplecticBlockTwoLeft_succ_succ,
    Units.val_one, Matrix.one_apply, show (0 : Fin (2 * 1)).succ.succ ≠
      (1 : Fin (2 * 1)).succ.succ by decide, ↓reduceIte] at h23
  simp [g₀] at h23

/-- Positive integral witness: there exists a nontrivial matrix in `stdSymplecticSubgroup 2 ℤ`
(and hence in `symplecticElemSubgroup 2 ℤ` by Kopeiko's lemma). -/
theorem exists_mem_symplecticElemSubgroup_int_of_stdSymplectic :
    ∃ g : GL (Fin (2 * 2)) ℤ,
      g ∈ stdSymplecticSubgroup 2 ℤ ∧ g ≠ 1 ∧ g ∈ symplecticElemSubgroup 2 ℤ := by
  obtain ⟨g₀, hg₀_eq, hg₀_std⟩ := exists_mem_stdSymplecticSubgroup_int
  let g : GL (Fin (2 * 2)) ℤ := blockTwoLeftGL 1 g₀
  have hg_std : g ∈ stdSymplecticSubgroup 2 ℤ := blockTwoLeftGL_mem_stdSymplecticSubgroup hg₀_std
  refine ⟨g, hg_std, fun h ↦ ?_,
    mem_stdSymplecticSubgroup_iff_mem_symplecticElemSubgroup.mp hg_std⟩
  have h23 := congrArg (fun M : GL (Fin (2 * 2)) ℤ ↦ (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ)
    (0 : Fin (2 * 1)).succ.succ (1 : Fin (2 * 1)).succ.succ) h
  simp only [g, coe_blockTwoLeftGL, Matrix.symplecticBlockTwoLeft_succ_succ, hg₀_eq,
    Units.val_one, Matrix.one_apply] at h23
  simp at h23

/-- Negative polynomial witness: `GL (Fin (2 * 2)) (Polynomial ℚ)` contains an element outside
`symplecticElemSubgroup 2 (Polynomial ℚ)`. -/
theorem exists_not_mem_symplecticElemSubgroup_rat_poly :
    ∃ g : GL (Fin (2 * 2)) (Polynomial ℚ), g ∉ symplecticElemSubgroup 2 (Polynomial ℚ) := by
  obtain ⟨g₀, hg₀_eq, _⟩ := exists_not_mem_stdSymplecticSubgroup_rat
  let g : GL (Fin (2 * 2)) (Polynomial ℚ) :=
    blockTwoLeftGL 1 (Matrix.GeneralLinearGroup.map Polynomial.C g₀)
  refine ⟨g, fun hg ↦ ?_⟩
  have hdet_val := congrArg Units.val
    (mem_stdSymplecticSubgroup_det_eq_one (symplecticElemSubgroup_le_stdSymplecticSubgroup 2 _ hg))
  rw [det_blockTwoLeftGL, val_det_apply, GeneralLinearGroup.val_map_apply,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, hg₀_eq, Matrix.det_fin_two,
    Units.val_one, ← Polynomial.C_1] at hdet_val
  have hC := Polynomial.C_injective hdet_val
  norm_num at hC

end EuclideanGeneration

end Matrix.GeneralLinearGroup
