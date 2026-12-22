module

public import PaperLib.LinearAlgebra.Alternating.JordanKronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial Pencil Kernel Chains and Uniqueness of Kronecker Indices

Given a commutative semiring, commutative ring, or field `K`, this module formalizes polynomial
pencil kernel chains `(A + λ B)(∑_{n=0}^d λ^n c_n) = 0` (`IsPencilPolyKernel`,
`pencilPolyKernelSubmodule`), proving vanishing on Jordan blocks, support/degree bounds on
Kronecker blocks, the Bolsinov-Zhang degree-matching theorem, uniqueness of `kroneckerSizes`
under `SkewPencilEquiv`, and concrete non-equivalence witnesses under standard Lean axioms.

## References

* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open SkewPencilBlock
open scoped Matrix

universe u

private lemma sum_fin_get_eq_map_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← List.sum_ofFn]; congr 1; ext i; simp

private lemma kronecker_matA_mulVec {K : Type u} [CommRing K] {m : ℕ}
    (v : Fin (kronecker m : SkewPencilBlock K).dim → K) :
    (kronecker m : SkewPencilBlock K).matA *ᵥ v =
      ((1 : K) • (kronecker m : SkewPencilBlock K).matA +
        (0 : K) • (kronecker m : SkewPencilBlock K).matB) *ᵥ v := by simp

private lemma kronecker_matB_mulVec {K : Type u} [CommRing K] {m : ℕ}
    (v : Fin (kronecker m : SkewPencilBlock K).dim → K) :
    (kronecker m : SkewPencilBlock K).matB *ᵥ v =
      ((0 : K) • (kronecker m : SkewPencilBlock K).matA +
        (1 : K) • (kronecker m : SkewPencilBlock K).matB) *ᵥ v := by simp

/-- A sequence `c : ℕ → V` is a polynomial pencil kernel chain of degree bound `d` for `(A, B)`
if `c n = 0` for all `n > d`, `A (c 0) = 0`, and `A (c (n + 1)) + B (c n) = 0` for all `n : ℕ`
(encoding `(A + λ B) ∑_{n=0}^d λ^n c_n = 0`). -/
def IsPencilPolyKernel {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (A B : BilinForm K V) (d : ℕ) (c : ℕ → V) : Prop :=
  (∀ n, d < n → c n = 0) ∧ A (c 0) = 0 ∧ ∀ n, A (c (n + 1)) + B (c n) = 0

@[simp, grind =]
theorem isPencilPolyKernel_iff {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (A B : BilinForm K V) (d : ℕ) (c : ℕ → V) :
    IsPencilPolyKernel A B d c ↔
      (∀ n, d < n → c n = 0) ∧ A (c 0) = 0 ∧ ∀ n, A (c (n + 1)) + B (c n) = 0 := by rfl

/-- `IsPencilPolyKernel` is invariant under `SkewPencilEquiv`. -/
theorem SkewPencilEquiv.isPencilPolyKernel_comp_iff {K V V' : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid V'] [Module K V']
    {A B : BilinForm K V} {A' B' : BilinForm K V'}
    (e : SkewPencilEquiv A B A' B') (d : ℕ) (c : ℕ → V) :
    IsPencilPolyKernel A' B' d (fun n ↦ e (c n)) ↔ IsPencilPolyKernel A B d c := by
  have hA0 : ∀ x : V, A' (e x) = 0 ↔ A x = 0 := fun x ↦ by
    simpa using e.mem_ker_linearComb_iff 1 0 x
  have hAB : ∀ x y : V, A' (e x) + B' (e y) = 0 ↔ A x + B y = 0 := fun x y ↦ by
    rw [LinearMap.ext_iff, LinearMap.ext_iff]
    refine ⟨fun h z ↦ ?_, fun h z' ↦ ?_⟩
    · have hz := h (e z)
      rwa [LinearMap.add_apply, LinearMap.zero_apply, e.map_first, e.map_second] at hz
    · have hz := h (e.symm z')
      rw [LinearMap.add_apply, LinearMap.zero_apply, ← e.map_first, ← e.map_second,
        e.apply_symm_apply] at hz
      simpa using hz
  simp only [isPencilPolyKernel_iff, map_eq_zero_iff e.toLinearEquiv e.toLinearEquiv.injective,
    hA0, hAB]

private lemma canonicalPencil_polyKernel_iff {K : Type u} [CommRing K]
    (blocks : List (SkewPencilBlock K)) (d : ℕ) (c : ℕ → SkewPencilCarrier K blocks) :
    IsPencilPolyKernel (canonicalPencilA blocks) (canonicalPencilB blocks) d c ↔
      ∀ i : Fin blocks.length,
        (∀ n, d < n → c n i = 0) ∧ (blocks.get i).matA *ᵥ c 0 i = 0 ∧
          ∀ n, (blocks.get i).matA *ᵥ c (n + 1) i + (blocks.get i).matB *ᵥ c n i = 0 := by
  have hA0 : canonicalPencilA blocks (c 0) = 0 ↔
      ∀ i : Fin blocks.length, (blocks.get i).matA *ᵥ c 0 i = 0 := by
    simpa using mem_ker_linearComb_canonicalPencil_iff blocks 1 0 (c 0)
  have hAB : ∀ n : ℕ, canonicalPencilA blocks (c (n + 1)) + canonicalPencilB blocks (c n) = 0 ↔
      ∀ i : Fin blocks.length,
        (blocks.get i).matA *ᵥ c (n + 1) i + (blocks.get i).matB *ᵥ c n i = 0 := fun n ↦ by
    simpa using linearComb_canonicalPencil_add_eq_zero_iff blocks 1 0 0 1 (c (n + 1)) (c n)
  rw [isPencilPolyKernel_iff, hA0]
  simp only [hAB, funext_iff (f := c _) (g := 0), Pi.zero_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ i ↦ ⟨fun n hn ↦ h1 n hn i, h2 i, fun n ↦ h3 n i⟩,
    fun h ↦ ⟨fun n hn i ↦ (h i).1 n hn, fun i ↦ (h i).2.1, fun n i ↦ (h i).2.2 n⟩⟩

private lemma jordanPairMatrix_one_zero_mulVec_eq_zero {K : Type u} [CommRing K] {r : ℕ}
    {v : Fin (2 * (r + 1)) → K} (hv : jordanPairMatrix r (1 : K) (0 : K) *ᵥ v = 0) : v = 0 := by
  ext ⟨j, hj⟩; rw [Pi.zero_apply]
  by_cases hlt : j < r + 1
  · have h := congrFun hv ⟨(r + 1) + j, by omega⟩
    rw [jordanPairMatrix_mulVec_lower (1 : K) (0 : K) v j hlt, Pi.zero_apply] at h
    split_ifs at h <;> linear_combination -h
  · have h := congrFun hv ⟨j - (r + 1), by omega⟩
    rw [jordanPairMatrix_mulVec_upper (1 : K) (0 : K) v (j - (r + 1)) (by omega),
      Pi.zero_apply] at h
    rw [show (⟨(r + 1) + (j - (r + 1)), by omega⟩ : Fin (2 * (r + 1))) = ⟨j, hj⟩ by
      ext; dsimp; omega] at h
    split_ifs at h <;> linear_combination h

private lemma blockPolyKernel_eq_zero_of_not_isKronecker {K : Type u} [CommRing K]
    {b : SkewPencilBlock K} (hnb : ¬ b.IsKronecker) (d : ℕ) {g : ℕ → Fin b.dim → K}
    (hdeg : ∀ n, d < n → g n = 0) (h0 : b.matA *ᵥ g 0 = 0)
    (hstep : ∀ n, b.matA *ᵥ g (n + 1) + b.matB *ᵥ g n = 0) (n : ℕ) : g n = 0 := by
  cases b with
  | kronecker m => exact absurd (isKronecker_kronecker m) hnb
  | jordanFinite r μ₀ =>
    have hB : (jordanFinite r μ₀).matB = jordanPairMatrix r (1 : K) (0 : K) := by
      simpa using linearComb_jordanFinite_eq r μ₀ 0 1
    by_cases hgt : d < n
    · exact hdeg n hgt
    · suffices hdown : ∀ t : ℕ, t ≤ d + 1 → g (d + 1 - t) = 0 by
        simpa [show d + 1 - (d + 1 - n) = n by omega] using hdown (d + 1 - n) (by omega)
      intro t ht; induction t with
      | zero => exact hdeg (d + 1) (Nat.lt_succ_self d)
      | succ t ih =>
        have hk := hstep (d + 1 - (t + 1))
        rw [show d + 1 - (t + 1) + 1 = d + 1 - t by omega, ih (by omega), Matrix.mulVec_zero,
          zero_add, hB] at hk
        exact jordanPairMatrix_one_zero_mulVec_eq_zero hk
  | jordanInfty r =>
    have hA : (jordanInfty r : SkewPencilBlock K).matA = jordanPairMatrix r (1 : K) (0 : K) := by
      simpa using linearComb_jordanInfty_eq r (1 : K) 0
    induction n with
    | zero => rw [hA] at h0; exact jordanPairMatrix_one_zero_mulVec_eq_zero h0
    | succ n ih =>
      have hk := hstep n; rw [ih, Matrix.mulVec_zero, add_zero, hA] at hk
      exact jordanPairMatrix_one_zero_mulVec_eq_zero hk

/-- Any polynomial pencil kernel chain for `(canonicalPencilA blocks, canonicalPencilB blocks)`
vanishes identically on every non-Kronecker (Jordan) block coordinate. -/
theorem IsPencilPolyKernel.eq_zero_of_not_isKronecker {K : Type u} [CommRing K]
    {blocks : List (SkewPencilBlock K)} {d : ℕ} {c : ℕ → SkewPencilCarrier K blocks}
    (hc : IsPencilPolyKernel (canonicalPencilA blocks) (canonicalPencilB blocks) d c)
    (i : Fin blocks.length) (hni : ¬ (blocks.get i).IsKronecker) (n : ℕ) :
    c n i = 0 := by
  rcases (canonicalPencil_polyKernel_iff blocks d c).mp hc i with ⟨hdeg, h0, hstep⟩
  exact blockPolyKernel_eq_zero_of_not_isKronecker hni d hdeg h0 hstep n

private lemma blockPolyKernel_kronecker_props {K : Type u} [CommRing K] {m : ℕ}
    {g : ℕ → Fin (kronecker m : SkewPencilBlock K).dim → K}
    (h0 : (kronecker m : SkewPencilBlock K).matA *ᵥ g 0 = 0)
    (hstep : ∀ n, (kronecker m : SkewPencilBlock K).matA *ᵥ g (n + 1) +
      (kronecker m : SkewPencilBlock K).matB *ᵥ g n = 0) :
    (∀ n : ℕ, ∀ r : ℕ, (hr : r < m) → g n ⟨m + 1 + r, by simp; omega⟩ = 0) ∧
      (∀ r : ℕ, (hr : r < m) → g 0 ⟨r, by simp; omega⟩ = 0) ∧
      (∀ n : ℕ, ∀ k : ℕ, (hk : k ≤ m) →
        g n ⟨k, by simp; omega⟩ = (-1 : K) ^ k * g (n + k) ⟨0, by simp⟩) := by
  have hlast : ∀ n : ℕ, ∀ r : ℕ, (hr : r < m) → g n ⟨m + 1 + r, by simp; omega⟩ = 0 := by
    intro n; induction n with
    | zero =>
      intro r hr; have hc := congrFun h0 ⟨r, by simp; omega⟩
      rw [kronecker_matA_mulVec, kronecker_mulVec_first 1 0 (g 0) r (by omega),
        Pi.zero_apply] at hc
      simpa [hr] using hc
    | succ n ih =>
      intro r hr; cases r with
      | zero =>
        have hc := congrFun (hstep n) ⟨0, by simp⟩
        rw [Pi.add_apply, kronecker_matA_mulVec, kronecker_matB_mulVec,
          kronecker_mulVec_first 1 0 (g (n + 1)) 0 (Nat.zero_le m),
          kronecker_mulVec_first 0 1 (g n) 0 (Nat.zero_le m), Pi.zero_apply] at hc
        simpa [hr] using hc
      | succ r =>
        have hc := congrFun (hstep n) ⟨r + 1, by simp; omega⟩
        rw [Pi.add_apply, kronecker_matA_mulVec, kronecker_matB_mulVec,
          kronecker_mulVec_first 1 0 (g (n + 1)) (r + 1) (by omega),
          kronecker_mulVec_first 0 1 (g n) (r + 1) (by omega), Pi.zero_apply] at hc
        have heq : (⟨m + (r + 1), by simp; omega⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
            ⟨m + 1 + r, by simp; omega⟩ := by ext; dsimp; omega
        simp only [hr, ↓reduceDIte, one_mul, zero_mul, add_zero, Nat.succ_pos, heq,
          ih r (by omega)] at hc
        exact hc
  have hz0 : ∀ r : ℕ, (hr : r < m) → g 0 ⟨r, by simp; omega⟩ = 0 := fun r hr ↦ by
    have hc := congrFun h0 ⟨m + 1 + r, by simp; omega⟩
    rw [kronecker_matA_mulVec, kronecker_mulVec_last 1 0 (g 0) r hr, Pi.zero_apply] at hc
    linear_combination -hc
  have hrec : ∀ n : ℕ, ∀ r : ℕ, (hr : r < m) →
      g n ⟨r + 1, by simp; omega⟩ = -g (n + 1) ⟨r, by simp; omega⟩ := fun n r hr ↦ by
    have hc := congrFun (hstep n) ⟨m + 1 + r, by simp; omega⟩
    rw [Pi.add_apply, kronecker_matA_mulVec, kronecker_matB_mulVec,
      kronecker_mulVec_last 1 0 (g (n + 1)) r hr,
      kronecker_mulVec_last 0 1 (g n) r hr, Pi.zero_apply] at hc
    linear_combination -hc
  refine ⟨hlast, hz0, fun n k hk ↦ ?_⟩
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [hrec n k (by omega), ih (n + 1) (by omega), pow_succ,
      show n + 1 + k = n + (k + 1) by omega]; ring

private lemma blockPolyKernel_zero_eq_smul_and_le {K : Type u} [CommRing K]
    (b : SkewPencilBlock K) {d m : ℕ} (hb : b = .kronecker m) {g : ℕ → Fin b.dim → K}
    (hdeg : ∀ n, d < n → g n = 0) (h0 : b.matA *ᵥ g 0 = 0)
    (hstep : ∀ n, b.matA *ᵥ g (n + 1) + b.matB *ᵥ g n = 0) :
    (∀ j : Fin b.dim, j.val ≠ m → g 0 j = 0) ∧
      (g 0 ⟨m, by subst hb; simp; omega⟩ ≠ 0 → m ≤ d) := by
  subst hb; rcases blockPolyKernel_kronecker_props h0 hstep with ⟨hlast, hz0, hpow⟩
  refine ⟨fun ⟨j, hj⟩ hne ↦ ?_, fun hne ↦ ?_⟩
  · dsimp only at hne; have hj' : j < 2 * m + 1 := by simpa using hj
    by_cases hlt : j < m
    · exact hz0 j hlt
    · rw [show (⟨j, hj⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
        ⟨m + 1 + (j - (m + 1)), by simp; omega⟩ by ext; dsimp; omega]
      exact hlast 0 (j - (m + 1)) (by omega)
  · by_contra hlt; push Not at hlt
    have hm := hpow 0 m le_rfl
    rw [zero_add, hdeg m hlt, Pi.zero_apply, mul_zero] at hm; exact hne hm

/-- On a Kronecker block `.kronecker m`, the leading vector `c 0 i` of any polynomial pencil
kernel chain vanishes outside index `m`, and if `c 0 i ⟨m, _⟩ ≠ 0` then `m ≤ d`. -/
theorem IsPencilPolyKernel.kronecker_zero_eq_smul_and_le {K : Type u} [CommRing K]
    {blocks : List (SkewPencilBlock K)} {d m : ℕ} {c : ℕ → SkewPencilCarrier K blocks}
    (hc : IsPencilPolyKernel (canonicalPencilA blocks) (canonicalPencilB blocks) d c)
    (i : Fin blocks.length) (hbi : blocks.get i = .kronecker m) :
    (∀ j : Fin (blocks.get i).dim, j.val ≠ m → c 0 i j = 0) ∧
      (c 0 i ⟨m, by rw [hbi]; simp; omega⟩ ≠ 0 → m ≤ d) := by
  rcases (canonicalPencil_polyKernel_iff blocks d c).mp hc i with ⟨hdeg, h0, hstep⟩
  exact blockPolyKernel_zero_eq_smul_and_le (blocks.get i) hbi hdeg h0 hstep

/-- **Bolsinov-Zhang degree-matching bijection**: if `(V, A, B)` is simultaneously equivalent to
a pure Kronecker block pencil `blocks` and admits `q = blocks.length` polynomial kernel chains
`c j` of degree bounds `deg j` whose constant terms `c j 0` are `K`-linearly independent, then
there exists a bijection `σ : Fin q ≃ Fin blocks.length` with
`(blocks.get (σ j)).halfIndex ≤ deg j` for every `j`. -/
theorem exists_equiv_halfIndex_le_of_isPencilPolyKernel {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A B : BilinForm K V} {blocks : List (SkewPencilBlock K)}
    (hKron : ∀ b ∈ blocks, b.IsKronecker)
    (e : SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks))
    {q : ℕ} (hq : q = blocks.length) {deg : Fin q → ℕ} {c : Fin q → ℕ → V}
    (hc : ∀ j : Fin q, IsPencilPolyKernel A B (deg j) (c j))
    (hli : LinearIndependent K (fun j : Fin q ↦ c j 0)) :
    ∃ σ : Fin q ≃ Fin blocks.length, ∀ j : Fin q, (blocks.get (σ j)).halfIndex ≤ deg j := by
  subst hq
  rcases Nat.eq_zero_or_pos blocks.length with hlen | hlen
  · exact ⟨Equiv.refl _, fun j ↦ absurd j.isLt (by omega)⟩
  · have hne_fin : Nonempty (Fin blocks.length) := ⟨⟨0, hlen⟩⟩
    let idx (i : Fin blocks.length) : Fin (blocks.get i).dim :=
      ⟨(blocks.get i).halfIndex, by
        rw [dim_eq_two_mul_halfIndex_add_one (hKron _ (blocks.get_mem i))]; omega⟩
    let row (j i : Fin blocks.length) : K := e (c j 0) i (idx i)
    let emb : (Fin blocks.length → K) →ₗ[K] SkewPencilCarrier K blocks :=
      { toFun := fun w i ↦ w i • Pi.single (idx i) 1
        map_add' := fun w₁ w₂ ↦ by ext i r; simp [add_mul]
        map_smul' := fun a w ↦ by ext i r; simp [mul_assoc] }
    have hemb_row : (emb ∘ row) = fun j : Fin blocks.length ↦ e (c j 0) := by
      ext j i r
      have hci := (e.isPencilPolyKernel_comp_iff (deg j) (c j)).mpr (hc j)
      rcases (isKronecker_iff_exists _).mp (hKron _ (blocks.get_mem i)) with ⟨m, hm⟩
      rcases hci.kronecker_zero_eq_smul_and_le i hm with ⟨hzero, _⟩
      by_cases hr : r = idx i
      · subst hr; simp [emb, row]
      · have hhalf : (blocks.get i).halfIndex = m := by rw [hm, halfIndex_kronecker]
        simp [emb, Pi.single_eq_of_ne hr, hzero r (fun hv ↦ hr (Fin.ext (hv.trans hhalf.symm)))]
    have hli_e : LinearIndependent K (fun j : Fin blocks.length ↦ e (c j 0)) :=
      e.toLinearEquiv.toLinearMap.linearIndependent_iff_of_injOn
        e.toLinearEquiv.injective.injOn |>.mpr hli
    let bRow : Module.Basis (Fin blocks.length) K (Fin blocks.length → K) :=
      basisOfLinearIndependentOfCardEqFinrank
        (LinearIndependent.of_comp emb (hemb_row.symm ▸ hli_e)) (by simp)
    have hdet_ne : (Matrix.of row).det ≠ 0 := by
      have hunit := (Pi.basisFun K (Fin blocks.length)).isUnit_det bRow
      rw [Pi.basisFun_det_apply, show Matrix.of bRow = Matrix.of row by ext; simp [bRow]] at hunit
      exact hunit.ne_zero
    rw [Matrix.det_apply] at hdet_ne
    have hex : ∃ τ : Equiv.Perm (Fin blocks.length),
        ∏ i : Fin blocks.length, row (τ i) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdet_ne (Finset.sum_eq_zero fun τ _ ↦ by simp [Matrix.of_apply, hall τ])
    rcases hex with ⟨τ, hτ⟩
    refine ⟨τ.symm, fun j ↦ ?_⟩
    have hprod := Finset.prod_ne_zero_iff.mp hτ (τ.symm j) (Finset.mem_univ _)
    simp only [Equiv.apply_symm_apply] at hprod
    have hci := (e.isPencilPolyKernel_comp_iff (deg j) (c j)).mpr (hc j)
    rcases (isKronecker_iff_exists _).mp (hKron _ (blocks.get_mem (τ.symm j))) with ⟨m, hm⟩
    rcases hci.kronecker_zero_eq_smul_and_le (τ.symm j) hm with ⟨_, hle⟩
    have hhalf : (blocks.get (τ.symm j)).halfIndex = m := by rw [hm, halfIndex_kronecker]
    rw [hhalf]; apply hle
    rwa [← show idx (τ.symm j) = ⟨m, by rw [hm]; simp; omega⟩ from Fin.ext hhalf]

/-- **Bolsinov-Zhang Kronecker index identification (half-index sum form)**: under the hypotheses
of `exists_equiv_halfIndex_le_of_isPencilPolyKernel`, if additionally
`∑ j, deg j ≤ ∑ i, (blocks.get i).halfIndex`, then the multiset of Kronecker block sizes equals
`{2 * deg j + 1}`. -/
theorem kroneckerSizes_eq_of_isPencilPolyKernel_sum_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A B : BilinForm K V} {blocks : List (SkewPencilBlock K)}
    (hKron : ∀ b ∈ blocks, b.IsKronecker)
    (e : SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks))
    {q : ℕ} (hq : q = blocks.length) {deg : Fin q → ℕ} {c : Fin q → ℕ → V}
    (hc : ∀ j : Fin q, IsPencilPolyKernel A B (deg j) (c j))
    (hli : LinearIndependent K (fun j : Fin q ↦ c j 0))
    (hsum : ∑ j : Fin q, deg j ≤ ∑ i : Fin blocks.length, (blocks.get i).halfIndex) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes =
      Multiset.ofList (List.ofFn fun j : Fin q ↦ 2 * deg j + 1) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_halfIndex_le_of_isPencilPolyKernel hKron e hq hc hli
  have hsum_σ : ∑ i : Fin blocks.length, (blocks.get i).halfIndex =
      ∑ j : Fin q, (blocks.get (σ j)).halfIndex :=
    (Equiv.sum_comp σ fun i ↦ (blocks.get i).halfIndex).symm
  have heq_sum : ∑ j : Fin q, (blocks.get (σ j)).halfIndex = ∑ j : Fin q, deg j :=
    le_antisymm (Finset.sum_le_sum fun j _ ↦ hσ j) (hsum_σ ▸ hsum)
  have heq_j : ∀ j : Fin q, (blocks.get (σ j)).halfIndex = deg j := fun j ↦
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hσ k).mp heq_sum j (Finset.mem_univ j)
  have hkron_list : blocks.filterMap kroneckerSize? =
      List.ofFn fun i : Fin blocks.length ↦ 2 * (blocks.get i).halfIndex + 1 := by
    clear e hq deg c hc hli hsum σ hσ hsum_σ heq_sum heq_j
    induction blocks with
    | nil => simp
    | cons b bs ih =>
      rcases (isKronecker_iff_exists _).mp (hKron b List.mem_cons_self) with ⟨m, rfl⟩
      simp [List.ofFn_succ, ih fun b' hb' ↦ hKron b' (List.mem_cons_of_mem _ hb')]
  have hval : ∀ {n : ℕ} (f : Fin n → ℕ),
      Multiset.ofList (List.ofFn f) = (Finset.univ : Finset (Fin n)).val.map f := fun f ↦ by
    rw [List.ofFn_eq_map]; rfl
  rw [jordanKroneckerInvariantsOfBlocks_kroneckerSizes, hkron_list, hval, hval]; symm
  calc (Finset.univ : Finset (Fin q)).val.map (fun j ↦ 2 * deg j + 1)
      = (Finset.univ : Finset (Fin q)).val.map
          (fun j ↦ 2 * (blocks.get (σ j)).halfIndex + 1) := by congr 1; ext j; rw [heq_j]
    _ = ((Finset.univ : Finset (Fin q)).val.map σ).map
          (fun i ↦ 2 * (blocks.get i).halfIndex + 1) := by rw [Multiset.map_map]; rfl
    _ = (Finset.univ : Finset (Fin blocks.length)).val.map
          (fun i ↦ 2 * (blocks.get i).halfIndex + 1) := by
        congr 1; exact congr_arg Finset.val (Finset.map_univ_equiv σ)

/-- **Bolsinov-Zhang Kronecker index identification (`finrank` form)**: under the hypotheses of
`exists_equiv_halfIndex_le_of_isPencilPolyKernel`, if
`∑ j, (2 * deg j + 1) ≤ Module.finrank K V`, then the multiset of Kronecker block sizes equals
`{2 * deg j + 1}`. -/
theorem kroneckerSizes_eq_of_isPencilPolyKernel_finrank_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A B : BilinForm K V} {blocks : List (SkewPencilBlock K)}
    (hKron : ∀ b ∈ blocks, b.IsKronecker)
    (e : SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks))
    {q : ℕ} (hq : q = blocks.length) {deg : Fin q → ℕ} {c : Fin q → ℕ → V}
    (hc : ∀ j : Fin q, IsPencilPolyKernel A B (deg j) (c j))
    (hli : LinearIndependent K (fun j : Fin q ↦ c j 0))
    (hdim : ∑ j : Fin q, (2 * deg j + 1) ≤ Module.finrank K V) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes =
      Multiset.ofList (List.ofFn fun j : Fin q ↦ 2 * deg j + 1) := by
  apply kroneckerSizes_eq_of_isPencilPolyKernel_sum_eq hKron e hq hc hli
  rw [e.toLinearEquiv.finrank_eq, finrank_skewPencilCarrier,
    ← sum_fin_get_eq_map_sum blocks dim] at hdim
  have hdim_sum : ∑ i : Fin blocks.length, (blocks.get i).dim =
      ∑ i : Fin blocks.length, (2 * (blocks.get i).halfIndex + 1) :=
    Finset.sum_congr rfl fun i _ ↦ dim_eq_two_mul_halfIndex_add_one (hKron _ (blocks.get_mem i))
  rw [hdim_sum] at hdim
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, hq] at hdim
  omega

private def extendZero {α : Type*} [Zero α] (d : ℕ) (c : Fin (d + 1) → α) (n : ℕ) : α :=
  if h : n < d + 1 then c ⟨n, h⟩ else 0

@[simp] private lemma extendZero_lt {α : Type*} [Zero α] {d n : ℕ} (c : Fin (d + 1) → α)
    (h : n < d + 1) : extendZero d c n = c ⟨n, h⟩ := by simp [extendZero, h]

@[simp] private lemma extendZero_not_lt {α : Type*} [Zero α] {d n : ℕ} (c : Fin (d + 1) → α)
    (h : ¬ n < d + 1) : extendZero d c n = 0 := by simp [extendZero, h]

private lemma extendZero_zero {α : Type*} [Zero α] (d n : ℕ) :
    extendZero d (0 : Fin (d + 1) → α) n = 0 := by simp [extendZero]

private lemma extendZero_add {α : Type*} [AddZeroClass α] (d : ℕ) (c₁ c₂ : Fin (d + 1) → α)
    (n : ℕ) : extendZero d (c₁ + c₂) n = extendZero d c₁ n + extendZero d c₂ n := by
  dsimp [extendZero]; split_ifs <;> simp

private lemma extendZero_smul {K α : Type*} [Zero α] [SMulZeroClass K α] (d : ℕ) (a : K)
    (c : Fin (d + 1) → α) (n : ℕ) : extendZero d (a • c) n = a • extendZero d c n := by
  dsimp [extendZero]; split_ifs <;> simp

/-- Submodule of truncated polynomial pencil kernel chains `c : Fin (d + 1) → V` of degree bound
`d` for `(A, B)`. -/
def pencilPolyKernelSubmodule {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (A B : BilinForm K V) (d : ℕ) : Submodule K (Fin (d + 1) → V) where
  carrier := { c | IsPencilPolyKernel A B d (extendZero d c) }
  zero_mem' := ⟨fun _ _ ↦ by simp [extendZero], by simp, fun _ ↦ by simp [extendZero_zero]⟩
  add_mem' {c₁ c₂} hc₁ hc₂ := by
    rcases hc₁ with ⟨_, h0₁, hs₁⟩; rcases hc₂ with ⟨_, h0₂, hs₂⟩
    refine ⟨fun n hn ↦ extendZero_not_lt _ (by omega), ?_, fun n ↦ ?_⟩
    · rw [extendZero_add, map_add, h0₁, h0₂, add_zero]
    · rw [extendZero_add, extendZero_add, map_add, map_add, add_add_add_comm, hs₁ n, hs₂ n,
        add_zero]
  smul_mem' a {c} hc := by
    rcases hc with ⟨_, h0, hs⟩
    refine ⟨fun n hn ↦ extendZero_not_lt _ (by omega), ?_, fun n ↦ ?_⟩
    · rw [extendZero_smul, map_smul, h0, smul_zero]
    · rw [extendZero_smul, extendZero_smul, map_smul, map_smul, ← smul_add, hs n, smul_zero]

@[simp, grind =]
theorem mem_pencilPolyKernelSubmodule_iff {K V : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] (A B : BilinForm K V) (d : ℕ) (c : Fin (d + 1) → V) :
    c ∈ pencilPolyKernelSubmodule A B d ↔
      IsPencilPolyKernel A B d (fun n ↦ if h : n < d + 1 then c ⟨n, h⟩ else 0) := by rfl

/-- `SkewPencilEquiv` preserves the dimension of `pencilPolyKernelSubmodule` at every degree
bound `d`. -/
theorem SkewPencilEquiv.finrank_pencilPolyKernelSubmodule_eq {K V V' : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    {A B : BilinForm K V} {A' B' : BilinForm K V'}
    (e : SkewPencilEquiv A B A' B') (d : ℕ) :
    Module.finrank K (pencilPolyKernelSubmodule A B d) =
      Module.finrank K (pencilPolyKernelSubmodule A' B' d) := by
  let φ : pencilPolyKernelSubmodule A B d ≃ₗ[K] pencilPolyKernelSubmodule A' B' d :=
    { toFun := fun c ↦ ⟨fun k ↦ e (c.val k), by
        rw [mem_pencilPolyKernelSubmodule_iff]
        have hfun : (fun n ↦ if h : n < d + 1 then e (c.val ⟨n, h⟩) else 0) =
            fun n ↦ e (if h : n < d + 1 then c.val ⟨n, h⟩ else 0) := by ext n; split_ifs <;> simp
        rw [hfun, e.isPencilPolyKernel_comp_iff]; exact c.property⟩
      invFun := fun c' ↦ ⟨fun k ↦ e.symm (c'.val k), by
        rw [mem_pencilPolyKernelSubmodule_iff]
        have hfun : (fun n ↦ if h : n < d + 1 then e.symm (c'.val ⟨n, h⟩) else 0) =
            fun n ↦ e.symm (if h : n < d + 1 then c'.val ⟨n, h⟩ else 0) := by
          ext n; split_ifs <;> simp
        rw [hfun, e.symm.isPencilPolyKernel_comp_iff]; exact c'.property⟩
      left_inv := fun c ↦ by ext k; simp
      right_inv := fun c' ↦ by ext k; simp
      map_add' := fun c₁ c₂ ↦ by ext k; exact map_add e.toLinearEquiv (c₁.val k) (c₂.val k)
      map_smul' := fun a c ↦ by ext k; exact map_smul e.toLinearEquiv a (c.val k) }
  exact φ.finrank_eq

private def blockPolySubmodule {K : Type u} [CommRing K] (b : SkewPencilBlock K) (d : ℕ) :
    Submodule K (Fin (d + 1) → Fin b.dim → K) where
  carrier := { c | b.matA *ᵥ extendZero d c 0 = 0 ∧
    ∀ n, b.matA *ᵥ extendZero d c (n + 1) + b.matB *ᵥ extendZero d c n = 0 }
  zero_mem' := by simp [extendZero_zero]
  add_mem' {c₁ c₂} hc₁ hc₂ := ⟨by
    rw [extendZero_add, Matrix.mulVec_add, hc₁.1, hc₂.1, add_zero], fun n ↦ by
    rw [extendZero_add, extendZero_add, Matrix.mulVec_add, Matrix.mulVec_add, add_add_add_comm,
      hc₁.2 n, hc₂.2 n, add_zero]⟩
  smul_mem' a {c} hc := ⟨by
    rw [extendZero_smul, Matrix.mulVec_smul, hc.1, smul_zero], fun n ↦ by
    rw [extendZero_smul, extendZero_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add,
      hc.2 n, smul_zero]⟩

private def mkKroneckerChain {K : Type u} [CommRing K] (m d : ℕ) (f : Fin (d + 1 - m) → K)
    (k : Fin (d + 1)) : Fin (kronecker m : SkewPencilBlock K).dim → K :=
  fun r ↦ if r.val ≤ m then
    if ht : m ≤ k.val + r.val ∧
        k.val + r.val ≤ d then (-1 : K) ^ r.val * f ⟨k.val + r.val - m, by omega⟩
    else 0 else 0

private lemma mkKroneckerChain_mem {K : Type u} [CommRing K] (m d : ℕ)
    (f : Fin (d + 1 - m) → K) :
    mkKroneckerChain m d f ∈ blockPolySubmodule (.kronecker m) d := by
  let g := extendZero d (mkKroneckerChain m d f)
  have hg_val : ∀ (n : ℕ) (r : Fin (kronecker m : SkewPencilBlock K).dim),
      g n r = if r.val ≤ m then
        if ht : m ≤ n + r.val ∧
            n + r.val ≤ d then (-1 : K) ^ r.val * f ⟨n + r.val - m, by omega⟩ else 0
      else 0 := fun n r ↦ by
    by_cases hn : n < d + 1
    · change extendZero d (mkKroneckerChain m d f) n r = _; rw [extendZero_lt _ hn]; rfl
    · change extendZero d (mkKroneckerChain m d f) n r = _
      rw [extendZero_not_lt _ hn, Pi.zero_apply]; split_ifs <;> first | (exfalso; omega) | rfl
  change (kronecker m : SkewPencilBlock K).matA *ᵥ g 0 = 0 ∧
    ∀ n, (kronecker m : SkewPencilBlock K).matA *ᵥ g (n + 1) +
      (kronecker m : SkewPencilBlock K).matB *ᵥ g n = 0
  refine ⟨?_, fun n ↦ ?_⟩
  · ext ⟨j, hj⟩; rw [Pi.zero_apply, kronecker_matA_mulVec]
    have hj' : j < 2 * m + 1 := by simpa using hj
    by_cases hjm : j ≤ m
    · rw [kronecker_mulVec_first 1 0 (g 0) j hjm]
      have hmj : ∀ (h : m + 1 + j < (kronecker m : SkewPencilBlock K).dim),
          g 0 ⟨m + 1 + j, h⟩ = 0 := fun h ↦ by simp [hg_val, show ¬(m + 1 + j ≤ m) by omega]
      split_ifs <;> simp [hmj]
    · rw [show (⟨j, hj⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
        ⟨m + 1 + (j - (m + 1)), by simp; omega⟩ by ext; dsimp; omega,
        kronecker_mulVec_last 1 0 (g 0) (j - (m + 1)) (by omega)]
      simp [hg_val, show j - (m + 1) ≤ m by omega, show ¬(m ≤ j - (m + 1)) by omega]
  · ext ⟨j, hj⟩; rw [Pi.add_apply, Pi.zero_apply, kronecker_matA_mulVec, kronecker_matB_mulVec]
    have hj' : j < 2 * m + 1 := by simpa using hj
    by_cases hjm : j ≤ m
    · rw [kronecker_mulVec_first 1 0 (g (n + 1)) j hjm, kronecker_mulVec_first 0 1 (g n) j hjm]
      have hmj1 : ∀ (h : m + 1 + j < (kronecker m : SkewPencilBlock K).dim),
          g (n + 1) ⟨m + 1 + j, h⟩ = 0 := fun h ↦ by simp [hg_val, show ¬(m + 1 + j ≤ m) by omega]
      have hmj2 : ∀ (hj0 : 0 < j) (h : m + j < (kronecker m : SkewPencilBlock K).dim),
          g n ⟨m + j, h⟩ = 0 := fun hj0 h ↦ by simp [hg_val, show ¬(m + j ≤ m) by omega]
      by_cases h1 : j < m <;> by_cases h2 : 0 < j
      · simp [h1, h2, hmj1, hmj2 h2]
      · simp [h1, h2, hmj1]
      · simp [h1, h2, hmj2 h2]
      · simp [h1, h2]
    · have hr : j - (m + 1) < m := by omega
      rw [show (⟨j, hj⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
        ⟨m + 1 + (j - (m + 1)), by simp; omega⟩ by ext; dsimp; omega,
        kronecker_mulVec_last 1 0 (g (n + 1)) (j - (m + 1)) hr,
        kronecker_mulVec_last 0 1 (g n) (j - (m + 1)) hr]
      simp only [one_mul, zero_mul, add_zero, zero_add, hg_val]
      split_ifs <;> first
        | (exfalso; omega)
        | (rw [pow_succ, show (⟨n + 1 + (j - (m + 1)) - m, by omega⟩ : Fin (d + 1 - m)) =
              ⟨n + (j - (m + 1) + 1) - m, by omega⟩ by ext; dsimp; omega]; ring)
        | ring

private lemma blockPolySubmodule_eq_bot_of_not_isKronecker {K : Type u} [CommRing K]
    {b : SkewPencilBlock K} (hnb : ¬ b.IsKronecker) (d : ℕ) :
    blockPolySubmodule b d = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro c hc; ext k r
  have h0 := blockPolyKernel_eq_zero_of_not_isKronecker hnb d (g := extendZero d c)
    (fun n hn ↦ extendZero_not_lt c (by omega)) hc.1 hc.2 k.val
  simpa [extendZero_lt c k.isLt] using congrFun h0 r

private lemma finrank_blockPolySubmodule {K : Type u} [Field K] (b : SkewPencilBlock K) (d : ℕ) :
    Module.finrank K (blockPolySubmodule b d) =
      match b with | .kronecker m => d + 1 - m | _ => 0 := by
  cases b with
  | kronecker m =>
    let ψ : blockPolySubmodule (.kronecker m : SkewPencilBlock K) d ≃ₗ[K] (Fin (d + 1 - m) → K) :=
      { toFun := fun c s ↦ c.val ⟨m + s.val, by have := s.isLt; omega⟩ ⟨0, by simp⟩
        invFun := fun f ↦ ⟨mkKroneckerChain m d f, mkKroneckerChain_mem m d f⟩
        left_inv := fun c ↦ by
          rcases blockPolyKernel_kronecker_props c.property.1 c.property.2 with ⟨hlast, hz0, hpow⟩
          ext k ⟨r, hr⟩; have hr' : r < 2 * m + 1 := by simpa using hr
          dsimp only [mkKroneckerChain]
          by_cases hrm : r ≤ m
          · simp only [hrm, ↓reduceIte]
            have hkr := hpow k.val r hrm; rw [extendZero_lt c.val k.isLt] at hkr
            split_ifs with ht
            · have hlt_kr : k.val + r < d + 1 := by omega
              rw [hkr, extendZero_lt c.val hlt_kr, show (⟨m + (k.val + r - m), by omega⟩ :
                Fin (d + 1)) = ⟨k.val + r, hlt_kr⟩ by ext; dsimp; omega]
            · by_cases hlt_m : k.val + r < m
              · have h0_kr := hpow 0 (k.val + r) (by omega)
                rw [hz0 (k.val + r) hlt_m, zero_add] at h0_kr
                have hg_kr : extendZero d c.val (k.val + r) ⟨0, by simp⟩ = 0 := by
                  simpa [← mul_assoc, ← pow_add, show k.val + r + (k.val + r) = 2 * (k.val + r) by
                    omega, pow_mul] using congr_arg ((-1 : K) ^ (k.val + r) * ·) h0_kr.symm
                rw [hkr, hg_kr, mul_zero]
              · rw [hkr, extendZero_not_lt c.val (by omega), Pi.zero_apply, mul_zero]
          · simp only [hrm, ↓reduceIte]
            have hl := hlast k.val (r - (m + 1)) (by omega); rw [extendZero_lt c.val k.isLt] at hl
            rw [show (⟨r, hr⟩ : Fin (kronecker m : SkewPencilBlock K).dim) =
              ⟨m + 1 + (r - (m + 1)), by simp; omega⟩ by ext; dsimp; omega, hl]
        right_inv := fun f ↦ by
          ext s
          have ht : m ≤ (m + s.val) + 0 ∧ (m + s.val) + 0 ≤ d := by have := s.isLt; omega
          simp only [mkKroneckerChain]
          split_ifs <;> first
            | (exfalso; omega)
            | (simp only [pow_zero, one_mul]; congr 1; ext; dsimp; omega)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [ψ.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  | jordanFinite _ _ => rw [blockPolySubmodule_eq_bot_of_not_isKronecker (by simp), finrank_bot]
  | jordanInfty _ => rw [blockPolySubmodule_eq_bot_of_not_isKronecker (by simp), finrank_bot]

/-- Dimension of `pencilPolyKernelSubmodule (canonicalPencilA blocks) (canonicalPencilB blocks) d`
over a field `K`: each Kronecker block of size `k = 2m + 1` contributes `d + 1 - k / 2`, while
Jordan blocks contribute `0`. -/
theorem finrank_pencilPolyKernelSubmodule_canonicalPencil {K : Type u} [Field K]
    (blocks : List (SkewPencilBlock K)) (d : ℕ) :
    Module.finrank K
        (pencilPolyKernelSubmodule (canonicalPencilA blocks) (canonicalPencilB blocks) d) =
      (((jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes).map
        fun k ↦ d + 1 - k / 2).sum := by
  have hext_i : ∀ (c : Fin (d + 1) → SkewPencilCarrier K blocks) (i : Fin blocks.length) (n : ℕ),
      (extendZero d c n) i = extendZero d (fun k ↦ c k i) n := fun c i n ↦ by
    dsimp [extendZero]; split_ifs <;> rfl
  let φ : pencilPolyKernelSubmodule (canonicalPencilA blocks) (canonicalPencilB blocks) d ≃ₗ[K]
      ∀ i : Fin blocks.length, blockPolySubmodule (blocks.get i) d :=
    { toFun := fun c i ↦ ⟨fun k ↦ c.val k i, by
        have hc := (canonicalPencil_polyKernel_iff blocks d (extendZero d c.val)).mp c.property i
        exact ⟨by rw [← hext_i]; exact hc.2.1,
          fun n ↦ by rw [← hext_i, ← hext_i]; exact hc.2.2 n⟩⟩
      invFun := fun f ↦ ⟨fun k i ↦ (f i).val k, by
        change IsPencilPolyKernel _ _ d (extendZero d fun k i ↦ (f i).val k)
        rw [canonicalPencil_polyKernel_iff]; intro i
        refine ⟨fun n hn ↦ by rw [hext_i, extendZero_not_lt _ (by omega)], ?_, fun n ↦ ?_⟩
        · rw [hext_i]; exact (f i).property.1
        · rw [hext_i, hext_i]; exact (f i).property.2 n⟩
      left_inv := fun _ ↦ (by ext; rfl), right_inv := fun _ ↦ (by ext; rfl)
      map_add' := fun _ _ ↦ (by ext; rfl), map_smul' := fun _ _ ↦ (by ext; rfl) }
  rw [φ.finrank_eq, Module.finrank_pi_fintype, jordanKroneckerInvariantsOfBlocks_kroneckerSizes]
  simp only [finrank_blockPolySubmodule]
  rw [sum_fin_get_eq_map_sum blocks (fun b ↦ match b with | .kronecker m => d + 1 - m | _ => 0)]
  clear φ hext_i
  induction blocks with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih]; omega

/-- **Uniqueness of Kronecker block sizes**: if two block pencils over a field `K` are
simultaneously equivalent via `SkewPencilEquiv`, then their multisets of Kronecker block sizes
coincide. -/
theorem kroneckerSizes_eq_of_skewPencilEquiv {K : Type u} [Field K]
    {blocks₁ blocks₂ : List (SkewPencilBlock K)}
    (h : Nonempty (SkewPencilEquiv
      (canonicalPencilA blocks₁) (canonicalPencilB blocks₁)
      (canonicalPencilA blocks₂) (canonicalPencilB blocks₂))) :
    (jordanKroneckerInvariantsOfBlocks blocks₁).kroneckerSizes =
      (jordanKroneckerInvariantsOfBlocks blocks₂).kroneckerSizes := by
  rcases h with ⟨e⟩
  set S₁ := (jordanKroneckerInvariantsOfBlocks blocks₁).kroneckerSizes
  set S₂ := (jordanKroneckerInvariantsOfBlocks blocks₂).kroneckerSizes
  let G (S : Multiset ℕ) (n : ℕ) : ℕ := (S.map fun k ↦ n - k / 2).sum
  have hG : ∀ n : ℕ, G S₁ n = G S₂ n := fun n ↦ by
    cases n with
    | zero => simp [G]
    | succ d =>
      have hd := e.finrank_pencilPolyKernelSubmodule_eq d
      rwa [finrank_pencilPolyKernelSubmodule_canonicalPencil,
        finrank_pencilPolyKernelSubmodule_canonicalPencil] at hd
  have hstep : ∀ (S : Multiset ℕ) (m : ℕ),
      G S (m + 1) = G S m + (S.filter fun k ↦ k / 2 ≤ m).card := fun S m ↦ by
    have hpt : ∀ k : ℕ, m + 1 - k / 2 = (m - k / 2) + if k / 2 ≤ m then 1 else 0 :=
      fun _ ↦ by split_ifs <;> omega
    simp only [G, hpt]; clear hG e S₁ S₂ G hpt
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => by_cases ha : a / 2 ≤ m <;> simp [ha, ih] <;> omega
  have hle_card : ∀ m : ℕ,
      (S₁.filter fun k ↦ k / 2 ≤ m).card = (S₂.filter fun k ↦ k / 2 ≤ m).card := fun m ↦ by
    have := hG m; have := hG (m + 1); have := hstep S₁ m; have := hstep S₂ m; omega
  have hodd₁ : ∀ k ∈ S₁, k = 2 * (k / 2) + 1 := fun _ hk ↦ mem_kroneckerSizes_odd hk
  have hodd₂ : ∀ k ∈ S₂, k = 2 * (k / 2) + 1 := fun _ hk ↦ mem_kroneckerSizes_odd hk
  have hcount_odd : ∀ (S : Multiset ℕ), (∀ k ∈ S, k = 2 * (k / 2) + 1) → ∀ m : ℕ,
      (S.filter fun k ↦ k / 2 ≤ m + 1).card =
        (S.filter fun k ↦ k / 2 ≤ m).card + Multiset.count (2 * (m + 1) + 1) S := by
    intro S hodd m; rw [Multiset.count_eq_card_filter_eq]
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha_odd := hodd a (Multiset.mem_cons_self a s)
      have ihs := ih fun k hk ↦ hodd k (Multiset.mem_cons_of_mem hk)
      by_cases h1 : a / 2 ≤ m
      · simp [h1, show a / 2 ≤ m + 1 by omega, show ¬(2 * (m + 1) + 1 = a) by omega, ihs]; omega
      · by_cases h2 : a / 2 ≤ m + 1
        · simp [h1, h2, show 2 * (m + 1) + 1 = a by omega, ihs]; omega
        · simp [h1, h2, show ¬(2 * (m + 1) + 1 = a) by omega, ihs]
  ext k
  by_cases heven : k % 2 = 0
  · rw [Multiset.count_eq_zero_of_notMem fun hk ↦ by have := hodd₁ k hk; omega,
      Multiset.count_eq_zero_of_notMem fun hk ↦ by have := hodd₂ k hk; omega]
  · rw [show k = 2 * (k / 2) + 1 by omega]
    cases hm : k / 2 with
    | zero =>
      have hc0 : ∀ (S : Multiset ℕ), (∀ a ∈ S, a = 2 * (a / 2) + 1) →
          (S.filter fun a ↦ a / 2 ≤ 0).card = Multiset.count 1 S := fun S ho ↦ by
        rw [Multiset.count_eq_card_filter_eq]; congr 1
        exact Multiset.filter_congr fun a ha ↦ by have := ho a ha; omega
      simp only [mul_zero, zero_add]
      have := hc0 S₁ hodd₁; have := hc0 S₂ hodd₂; have := hle_card 0; omega
    | succ m =>
      have := hle_card m; have := hle_card (m + 1)
      have := hcount_odd S₁ hodd₁ m; have := hcount_odd S₂ hodd₂ m; omega

/-- Concrete non-equivalence witness: the `3 × 3` Kronecker block `[.kronecker 1]` is not
simultaneously equivalent over any field `K` to three `1 × 1` zero blocks
`[.kronecker 0, .kronecker 0, .kronecker 0]`. -/
theorem not_nonempty_skewPencilEquiv_kronecker_one_three_zeros (K : Type u) [Field K] :
    ¬ Nonempty (SkewPencilEquiv
      (canonicalPencilA ([.kronecker 1] : List (SkewPencilBlock K)))
      (canonicalPencilB ([.kronecker 1] : List (SkewPencilBlock K)))
      (canonicalPencilA ([.kronecker 0, .kronecker 0, .kronecker 0] : List (SkewPencilBlock K)))
      (canonicalPencilB ([.kronecker 0, .kronecker 0, .kronecker 0] :
        List (SkewPencilBlock K)))) := by
  intro h
  have hcount := congr_arg (Multiset.count 3) (kroneckerSizes_eq_of_skewPencilEquiv h)
  simp at hcount

/-- Concrete non-equivalence witness: the `2 × 2` skew-Jordan block `[.jordanFinite 0 0]` is not
simultaneously equivalent over any field `K` to two `1 × 1` zero Kronecker blocks
`[.kronecker 0, .kronecker 0]`. -/
theorem not_nonempty_skewPencilEquiv_jordanFinite_two_zeros (K : Type u) [Field K] :
    ¬ Nonempty (SkewPencilEquiv
      (canonicalPencilA ([.jordanFinite 0 (0 : K)] : List (SkewPencilBlock K)))
      (canonicalPencilB ([.jordanFinite 0 (0 : K)] : List (SkewPencilBlock K)))
      (canonicalPencilA ([.kronecker 0, .kronecker 0] : List (SkewPencilBlock K)))
      (canonicalPencilB ([.kronecker 0, .kronecker 0] : List (SkewPencilBlock K)))) := by
  intro h
  have hcard := congr_arg Multiset.card (kroneckerSizes_eq_of_skewPencilEquiv h)
  simp at hcard

end LinearMap.BilinForm
