module

public import PaperLib.Combinatorics.Matroid.TutteEval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# The Merino–Welsh Inequality and Conjecture for Matroids

Develops the additive Merino–Welsh inequality and canonical conjecture (Merino and Welsh, 1999;
Chávez-Lomelí, Merino, Noble, and Ramírez-Ibáñez, *European J. Combin.* 32 (2011), 422–433;
Kung, *Adv. in Appl. Math.* 164 (2025), 102866) on finite matroids using their Tutte polynomials
`Matroid.tuttePoly`:

1. **Merino–Welsh inequality, NBC counting, and structural invariance**: `Matroid.MerinoWelshIneq M`
   states `2 * T_M(1, 1) ≤ T_M(2, 0) + T_M(0, 2)` on a finite matroid `M`. We establish the
   no-broken-circuit evaluation `T_M(2, 0) = |NBC(M)|`, strict positivity of `T_M(2, 0)` and
   `T_M(0, 2)` under looplessness and colooplessness, invariance under bundled matroid
   isomorphisms (`Iso.merinoWelshIneq_iff`) and Whitney duality (`merinoWelshIneq_dual_iff`), and
   orthant domination criteria.
2. **Direct sums of `U_{1, 2}`**: `Matroid.IsDirectSumUnifOneTwo M` characterizes matroids
   isomorphic to a finite direct sum `Matroid.sigma (fun _ : Fin k ↦ unif 1 2)`. We establish
   looplessness, colooplessness, rank/size identities, exact Tutte polynomial
   `(MvPolynomial.X 0 + MvPolynomial.X 1) ^ M.rank`, equality in the Merino–Welsh inequality, and
   closure of `Matroid.MerinoWelshIneq` under summing with direct sums of `U_{1, 2}`.
3. **Boundary-rank theorems and sharp equality classification**: proves `Matroid.MerinoWelshIneq`
   unconditionally for rank `0` and full rank, and establishes both `Matroid.MerinoWelshIneq` and
   the sharp equality equivalence (`↔ M.IsDirectSumUnifOneTwo`) for all loopless coloopless finite
   matroids of rank `1` or corank `1`.
4. **Canonical open conjecture and concrete witnesses**: states `Matroid.MerinoWelshConjecture`
   on `Matroid (Fin n)` with universe-polymorphic equivalence `merinoWelshConjecture_iff.{u}`
   and elimination `.holds.{u}`, together with non-vacuity and sharpness witnesses (`unif 2 4`,
   `Matroid.sigma (fun _ : Fin 2 ↦ unif 1 2)`, `emptyOn (Fin 0)`, `(unif 2 3).sum (unif 0 1)`,
   and `(unif 1 3).sum (unif 1 1)`).

## Main declarations

- `Matroid.eval_two_zero_tuttePoly_eq_ncard_isNBC`, `Matroid.eval_two_zero_tuttePoly_pos`,
  `Matroid.eval_zero_two_tuttePoly_pos`, `Matroid.MerinoWelshIneq`,
  `Matroid.Iso.merinoWelshIneq_iff`, `Matroid.merinoWelshIneq_dual_iff`,
  `Matroid.merinoWelshIneq_of_eval_zero_left`, `Matroid.merinoWelshIneq_of_eval_zero_right`:
  NBC counting, strict orthant positivity, the Merino–Welsh inequality, and basic API.
- `Matroid.IsDirectSumUnifOneTwo`, `Matroid.IsDirectSumUnifOneTwo.tuttePoly_eq`,
  `Matroid.IsDirectSumUnifOneTwo.merinoWelsh_eq`, `Matroid.IsDirectSumUnifOneTwo.sum`:
  structural API for direct sums of `U_{1, 2}`.
- `Matroid.merinoWelshIneq_of_rank_eq_zero`, `Matroid.merinoWelshIneq_of_rank_eq_ncard`,
  `Matroid.merinoWelshIneq_of_rank_eq_one`,
  `Matroid.merinoWelsh_eq_iff_isDirectSumUnifOneTwo_of_rank_eq_one`,
  `Matroid.merinoWelshIneq_of_rank_add_one_eq_ncard`,
  `Matroid.merinoWelsh_eq_iff_isDirectSumUnifOneTwo_of_rank_add_one_eq_ncard`:
  unconditional low-rank and boundary-rank theorems.
- `Matroid.MerinoWelshConjecture`, `Matroid.merinoWelshConjecture_iff`,
  `Matroid.MerinoWelshConjecture.holds`: canonical open conjecture and universe-polymorphic API.
- `Matroid.unif_two_four_merinoWelshIneq`, `Matroid.sigma_fin_two_unif_one_two_merinoWelsh`,
  `Matroid.emptyOn_merinoWelsh_eq`, `Matroid.not_merinoWelshIneq_sum_unif_two_three_zero_one`,
  `Matroid.not_merinoWelshIneq_sum_unif_one_three_one_one`: concrete positive and sharpness
  witnesses.

## References

* Joseph P. S. Kung, *Inconsequential results on the Merino-Welsh conjecture for Tutte
  polynomials*, arXiv:2105.01825 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. The Merino–Welsh Inequality and Basic Invariance -/

section Inequality

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The Merino–Welsh inequality `T_M(2, 0) + T_M(0, 2) ≥ 2 * T_M(1, 1)` for a matroid `M`. -/
def MerinoWelshIneq (M : Matroid α) : Prop :=
  2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤
    MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly

/-- Unfolded definition of `Matroid.MerinoWelshIneq`. -/
lemma merinoWelshIneq_def (M : Matroid α) :
    M.MerinoWelshIneq = (2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly) := rfl

/-- Characterization of `Matroid.MerinoWelshIneq`. -/
@[simp, grind =] lemma merinoWelshIneq_iff (M : Matroid α) :
    M.MerinoWelshIneq ↔ 2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤
      MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly := Iff.rfl

/-- `Matroid.MerinoWelshIneq` is invariant under bundled matroid isomorphisms. -/
theorem Iso.merinoWelshIneq_iff (e : M.Iso N) :
    M.MerinoWelshIneq ↔ N.MerinoWelshIneq := by
  rw [Matroid.merinoWelshIneq_iff, Matroid.merinoWelshIneq_iff, e.tuttePoly_eq]

/-- `Matroid.MerinoWelshIneq` is invariant under Whitney duality. -/
theorem merinoWelshIneq_dual_iff (M : Matroid α) [M.Finite] :
    M✶.MerinoWelshIneq ↔ M.MerinoWelshIneq := by
  simp only [merinoWelshIneq_iff, eval_tuttePoly_dual]
  omega

/-- If `2 * T_M(1, 1) ≤ T_M(0, 2)`, then `M` satisfies the Merino–Welsh inequality. -/
theorem merinoWelshIneq_of_eval_zero_left [M.Finite]
    (h : 2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤ MvPolynomial.eval ![0, 2] M.tuttePoly) :
    M.MerinoWelshIneq := by
  have hpos : (0 : ℤ) ≤ MvPolynomial.eval ![2, 0] M.tuttePoly := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact aeval_tuttePoly_nonneg (R := ℤ) (by norm_num) (by norm_num)
  rw [merinoWelshIneq_iff]
  omega

/-- For a finite matroid `M` on a linearly ordered type `α`, `T_M(2, 0)` equals the number of
no-broken-circuit (`NBC`) subsets of `M`. -/
theorem eval_two_zero_tuttePoly_eq_ncard_isNBC (M : Matroid α) [LinearOrder α] [M.Finite] :
    MvPolynomial.eval ![2, 0] M.tuttePoly = {I : Set α | M.IsNBC I}.ncard := by
  have heval : Polynomial.eval (-1 : ℤ)
      (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly) =
      MvPolynomial.eval ![2, 0] M.tuttePoly := by
    let φ : MvPolynomial (Fin 2) ℤ →+* ℤ :=
      (Polynomial.evalRingHom (-1 : ℤ)).comp
        (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)]).toRingHom
    change φ M.tuttePoly = MvPolynomial.eval ![2, 0] M.tuttePoly
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)) M.tuttePoly
    · simp [φ]
    · fin_cases i <;> simp [φ]
  have hchar : Polynomial.eval (-1 : ℤ) M.charPoly =
      (-1 : ℤ) ^ M.rank * MvPolynomial.eval ![2, 0] M.tuttePoly := by
    rw [charPoly_eq_aeval_tuttePoly, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, heval]
  have hfin_set : {I : Set α | M.IsNBC I}.Finite :=
    M.ground_finite.powerset.subset fun _ hI ↦ hI.subset_ground
  have _ : Finite {I : Set α // M.IsNBC I} := hfin_set.to_subtype
  have hrhs : Polynomial.eval (-1 : ℤ) M.charPoly =
      (-1 : ℤ) ^ M.rank * {I : Set α | M.IsNBC I}.ncard := by
    rw [charPoly_eq_finsum_isNBC, ← Polynomial.coe_evalRingHom,
      map_finsum (Polynomial.evalRingHom (-1 : ℤ)) (Set.toFinite _)]
    have hterm : ∀ I : {I : Set α // M.IsNBC I},
        (Polynomial.evalRingHom (-1 : ℤ))
          ((-1 : Polynomial ℤ) ^ (I : Set α).ncard * Polynomial.X ^ (M.rank - (I : Set α).ncard)) =
        (-1 : ℤ) ^ M.rank := fun ⟨I, hI⟩ ↦ by
      have hle : I.ncard ≤ M.rank := hI.indep.rk_eq_ncard ▸ M.rk_le_rank I
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X, ← pow_add,
        Nat.add_sub_of_le hle]
    simp_rw [hterm]
    rw [finsum_subtype_eq_finsum_cond (f := fun _ : Set α ↦ (-1 : ℤ) ^ M.rank) M.IsNBC]
    change (∑ᶠ i ∈ {I : Set α | M.IsNBC I}, (-1 : ℤ) ^ M.rank) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin_set, Finset.sum_const, nsmul_eq_mul,
      ← ncard_eq_toFinset_card _ hfin_set, mul_comm]
  have hsq : (-1 : ℤ) ^ M.rank * (-1 : ℤ) ^ M.rank = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc MvPolynomial.eval ![2, 0] M.tuttePoly
      = (-1 : ℤ) ^ M.rank * ((-1 : ℤ) ^ M.rank * MvPolynomial.eval ![2, 0] M.tuttePoly) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ M.rank * ((-1 : ℤ) ^ M.rank * {I : Set α | M.IsNBC I}.ncard) := by
          rw [← hchar, hrhs]
    _ = {I : Set α | M.IsNBC I}.ncard := by rw [← mul_assoc, hsq, one_mul]

/-- For every finite loopless matroid `M`, `T_M(2, 0)` is strictly positive. -/
theorem eval_two_zero_tuttePoly_pos (M : Matroid α) [M.Finite] [M.Loopless] :
    0 < MvPolynomial.eval ![2, 0] M.tuttePoly := by
  have h := pow_rank_le_aeval_zero_right M (R := ℤ) (x := 2) (by norm_num)
  rw [MvPolynomial.aeval_eq_eval] at h
  exact lt_of_lt_of_le (by positivity) h

/-- For every finite coloopless matroid `M`, `T_M(0, 2)` is strictly positive. -/
theorem eval_zero_two_tuttePoly_pos (M : Matroid α) [M.Finite] [M✶.Loopless] :
    0 < MvPolynomial.eval ![0, 2] M.tuttePoly := by
  have h := pow_corank_le_aeval_zero_left M (R := ℤ) (y := 2) (by norm_num)
  rw [MvPolynomial.aeval_eq_eval] at h
  exact lt_of_lt_of_le (by positivity) h

/-- If `2 * T_M(1, 1) ≤ T_M(2, 0)`, then `M` satisfies the Merino–Welsh inequality. -/
theorem merinoWelshIneq_of_eval_zero_right [M.Finite]
    (h : 2 * MvPolynomial.eval ![1, 1] M.tuttePoly ≤ MvPolynomial.eval ![2, 0] M.tuttePoly) :
    M.MerinoWelshIneq := by
  have hpos : (0 : ℤ) ≤ MvPolynomial.eval ![0, 2] M.tuttePoly := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact aeval_tuttePoly_nonneg (R := ℤ) (by norm_num) (by norm_num)
  rw [merinoWelshIneq_iff]
  omega

end Inequality

/-! ### 2. Direct Sums of `U_{1, 2}` -/

section DirectSumUnifOneTwo

variable {α β γ : Type*}

private lemma sigma_dual_eq {ι : Type*} {δ : ι → Type*} (M : (i : ι) → Matroid (δ i)) :
    (Matroid.sigma M)✶ = Matroid.sigma (fun i ↦ (M i)✶) := by
  refine ext_isBase (by simp) fun B hB ↦ ?_
  rw [dual_ground] at hB
  rw [dual_isBase_iff hB, sigma_isBase_iff, sigma_isBase_iff, sigma_ground_eq]
  refine forall_congr' fun i ↦ ?_
  have hpre : Sigma.mk i ⁻¹' ((univ.sigma fun j ↦ (M j).E) \ B) =
      (M i).E \ (Sigma.mk i ⁻¹' B) := by
    ext x
    simp
  have hsub : Sigma.mk i ⁻¹' B ⊆ (M i).E := fun x hx ↦ by
    have hmem := hB hx
    simpa using hmem
  rw [hpre, dual_isBase_iff hsub]

/-- Looplessness of a type-sum `M.sum N` is equivalent to looplessness of both summands. -/
theorem sum_loopless_iff (M : Matroid α) (N : Matroid β) :
    (M.sum N).Loopless ↔ M.Loopless ∧ N.Loopless := by
  rw [loopless_iff_forall_isNonloop, loopless_iff_forall_isNonloop, loopless_iff_forall_isNonloop]
  simp only [← indep_singleton, sum_ground, mem_union, mem_image]
  constructor
  · intro h
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hind := (sum_indep_iff M N).mp (h (Sum.inl a) (Or.inl ⟨a, ha, rfl⟩))
      have hinl : Sum.inl ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = {a} := by ext x; simp
      rw [hinl] at hind
      exact hind.1
    · have hind := (sum_indep_iff M N).mp (h (Sum.inr b) (Or.inr ⟨b, hb, rfl⟩))
      have hinr : Sum.inr ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = {b} := by ext y; simp
      rw [hinr] at hind
      exact hind.2
  · rintro ⟨hM, hN⟩ x (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [sum_indep_iff]
      have hinl : Sum.inl ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = {a} := by ext y; simp
      have hinr : Sum.inr ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = ∅ := by ext y; simp
      rw [hinl, hinr]
      exact ⟨hM a ha, N.empty_indep⟩
    · rw [sum_indep_iff]
      have hinl : Sum.inl ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = ∅ := by ext x; simp
      have hinr : Sum.inr ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = {b} := by ext y; simp
      rw [hinl, hinr]
      exact ⟨M.empty_indep, hN b hb⟩

/-- Looplessness of a sigma sum `Matroid.sigma M` is equivalent to looplessness of every
summand. -/
theorem sigma_loopless_iff {ι : Type*} {δ : ι → Type*} (M : (i : ι) → Matroid (δ i)) :
    (Matroid.sigma M).Loopless ↔ ∀ i, (M i).Loopless := by
  simp only [loopless_iff_forall_isNonloop, ← indep_singleton, sigma_ground_eq, mem_sigma_iff,
    mem_univ, true_and, Sigma.forall]
  constructor
  · intro h i x hx
    have hind := (sigma_indep_iff.mp (h i x hx)) i
    have hpre : Sigma.mk i ⁻¹' ({⟨i, x⟩} : Set ((j : ι) × δ j)) = {x} := by ext y; simp
    rwa [hpre] at hind
  · intro h i x hx j
    by_cases hij : j = i
    · subst hij
      have hpre : Sigma.mk j ⁻¹' ({⟨j, x⟩} : Set ((k : ι) × δ k)) = {x} := by ext y; simp
      rw [hpre]
      exact h j x hx
    · have hpre : Sigma.mk j ⁻¹' ({⟨i, x⟩} : Set ((k : ι) × δ k)) = ∅ := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, Sigma.mk.inj_iff, hij, false_and,
          notMem_empty]
      rw [hpre]
      exact (M j).empty_indep

/-- A matroid `M` is a finite direct sum of copies of `U_{1, 2}` if it is isomorphic to
`Matroid.sigma (fun _ : Fin k ↦ unif 1 2)` for some `k : ℕ` (with `k = 0` giving the empty
matroid). -/
def IsDirectSumUnifOneTwo (M : Matroid α) : Prop :=
  ∃ k : ℕ, M.IsIso (Matroid.sigma fun _ : Fin k ↦ unif 1 2)

/-- Unfolded definition of `Matroid.IsDirectSumUnifOneTwo`. -/
lemma isDirectSumUnifOneTwo_def (M : Matroid α) :
    M.IsDirectSumUnifOneTwo ↔ ∃ k : ℕ, M.IsIso (Matroid.sigma fun _ : Fin k ↦ unif 1 2) :=
  Iff.rfl

/-- `Matroid.IsDirectSumUnifOneTwo` is invariant under matroid isomorphism. -/
theorem Iso.isDirectSumUnifOneTwo_iff {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.IsDirectSumUnifOneTwo ↔ N.IsDirectSumUnifOneTwo :=
  ⟨fun ⟨k, ⟨h⟩⟩ ↦ ⟨k, ⟨e.symm.trans h⟩⟩, fun ⟨k, ⟨h⟩⟩ ↦ ⟨k, ⟨e.trans h⟩⟩⟩

/-- Every canonical finite sigma sum of `unif 1 2` is a direct sum of `U_{1, 2}`. -/
theorem isDirectSumUnifOneTwo_sigma (k : ℕ) :
    (Matroid.sigma fun _ : Fin k ↦ unif 1 2).IsDirectSumUnifOneTwo :=
  ⟨k, isIso_refl _⟩

/-- Every matroid with empty ground set satisfies `Matroid.IsDirectSumUnifOneTwo` (`k = 0`). -/
theorem isDirectSumUnifOneTwo_empty {M : Matroid α} (hE : M.E = ∅) :
    M.IsDirectSumUnifOneTwo := by
  let g : M.E ≃ (Matroid.sigma fun _ : Fin 0 ↦ unif 1 2).E :=
    { toFun := fun ⟨x, hx⟩ ↦ False.elim (by rw [hE] at hx; exact notMem_empty x hx)
      invFun := fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i
      left_inv := fun ⟨x, hx⟩ ↦ False.elim (by rw [hE] at hx; exact notMem_empty x hx)
      right_inv := fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i }
  refine ⟨0, ⟨Iso.ofForallIndep g fun I ↦ ?_⟩⟩
  have hI0 : I = ∅ := eq_empty_of_forall_notMem fun ⟨x, hx⟩ _ ↦ by
    rw [hE] at hx
    exact notMem_empty x hx
  subst hI0
  simp [M.empty_indep]

/-- The uniform matroid `unif 1 2` is a direct sum of `U_{1, 2}` (`k = 1`). -/
theorem isDirectSumUnifOneTwo_unif_one_two : (unif 1 2).IsDirectSumUnifOneTwo := by
  let f : Fin 2 ≃ ((i : Fin 1) × Fin 2) :=
    { toFun := fun x ↦ ⟨0, x⟩
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, x⟩ ↦ by rw [Fin.eq_zero i] }
  have hmap : (unif 1 2).mapEquiv f = Matroid.sigma (fun _ : Fin 1 ↦ unif 1 2) := by
    refine ext_indep (by simp) fun I _ ↦ ?_
    rw [mapEquiv_indep_iff, sigma_indep_iff, Fin.forall_fin_one]
    have himg : f.symm '' I = Sigma.mk (0 : Fin 1) ⁻¹' I := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨i, y⟩, hy, rfl⟩
        rwa [show i = (0 : Fin 1) from Fin.eq_zero i] at hy
      · intro hx
        exact ⟨⟨0, x⟩, hx, rfl⟩
    rw [himg]
  exact ⟨1, ⟨Iso.ofEquiv hmap⟩⟩

private def Iso.sum {δ : Type*} {M₁ : Matroid α} {N₁ : Matroid β}
    {M₂ : Matroid γ} {N₂ : Matroid δ} (e₁ : M₁.Iso N₁) (e₂ : M₂.Iso N₂) :
    (M₁.sum M₂).Iso (N₁.sum N₂) := by
  let toFun : (M₁.sum M₂).E → (N₁.sum N₂).E :=
    fun ⟨p, hp⟩ ↦ Sum.casesOn p
      (fun a hp ↦ ⟨Sum.inl (e₁.toEquiv ⟨a, by simpa using hp⟩).val, by simp⟩)
      (fun b hp ↦ ⟨Sum.inr (e₂.toEquiv ⟨b, by simpa using hp⟩).val, by simp⟩)
      hp
  let invFun : (N₁.sum N₂).E → (M₁.sum M₂).E :=
    fun ⟨q, hq⟩ ↦ Sum.casesOn q
      (fun c hq ↦ ⟨Sum.inl (e₁.toEquiv.symm ⟨c, by simpa using hq⟩).val, by simp⟩)
      (fun d hq ↦ ⟨Sum.inr (e₂.toEquiv.symm ⟨d, by simpa using hq⟩).val, by simp⟩)
      hq
  let g : (M₁.sum M₂).E ≃ (N₁.sum N₂).E :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | inl a =>
          apply Subtype.ext
          exact congrArg Sum.inl (congrArg Subtype.val (e₁.toEquiv.symm_apply_apply _))
        | inr b =>
          apply Subtype.ext
          exact congrArg Sum.inr (congrArg Subtype.val (e₂.toEquiv.symm_apply_apply _))
      right_inv := fun ⟨q, hq⟩ ↦ by
        cases q with
        | inl c =>
          apply Subtype.ext
          exact congrArg Sum.inl (congrArg Subtype.val (e₁.toEquiv.apply_symm_apply _))
        | inr d =>
          apply Subtype.ext
          exact congrArg Sum.inr (congrArg Subtype.val (e₂.toEquiv.apply_symm_apply _)) }
  refine Iso.ofForallIndep g fun I ↦ ?_
  have hsub1 : Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ γ)) ⊆ M₁.E := by
    rintro a ⟨⟨p, hp⟩, _, hEq⟩
    cases hEq
    simpa using hp
  have hsub2 : Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ γ)) ⊆ M₂.E := by
    rintro b ⟨⟨p, hp⟩, _, hEq⟩
    cases hEq
    simpa using hp
  have himg1 : Sum.inl ⁻¹' ((↑) '' (g '' I) : Set (β ⊕ δ)) =
      e₁.image (Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ γ))) := by
    ext c
    rw [Iso.image_def]
    constructor
    · rintro ⟨⟨q, hq⟩, ⟨⟨p, hp⟩, hI, hgp⟩, hqc⟩
      cases p with
      | inl a =>
        have hq_eq : Sum.inl (e₁.toEquiv ⟨a, by simpa using hp⟩).val = q :=
          congrArg Subtype.val hgp
        have hc : (e₁.toEquiv ⟨a, by simpa using hp⟩).val = c :=
          Sum.inl.inj (hq_eq.trans hqc)
        exact ⟨e₁.toEquiv ⟨a, by simpa using hp⟩,
          ⟨⟨a, by simpa using hp⟩, ⟨⟨Sum.inl a, hp⟩, hI, rfl⟩, rfl⟩, hc⟩
      | inr b =>
        have hq_eq : Sum.inr (e₂.toEquiv ⟨b, by simpa using hp⟩).val = q :=
          congrArg Subtype.val hgp
        exact absurd (hq_eq.trans hqc) (by simp)
    · rintro ⟨_, ⟨⟨a, ha⟩, ⟨⟨p, hp⟩, hI, hpa⟩, rfl⟩, rfl⟩
      have hpa' : p = Sum.inl a := hpa
      subst hpa'
      exact ⟨g ⟨Sum.inl a, hp⟩, ⟨⟨Sum.inl a, hp⟩, hI, rfl⟩, rfl⟩
  have himg2 : Sum.inr ⁻¹' ((↑) '' (g '' I) : Set (β ⊕ δ)) =
      e₂.image (Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ γ))) := by
    ext d
    rw [Iso.image_def]
    constructor
    · rintro ⟨⟨q, hq⟩, ⟨⟨p, hp⟩, hI, hgp⟩, hqd⟩
      cases p with
      | inl a =>
        have hq_eq : Sum.inl (e₁.toEquiv ⟨a, by simpa using hp⟩).val = q :=
          congrArg Subtype.val hgp
        exact absurd (hq_eq.trans hqd) (by simp)
      | inr b =>
        have hq_eq : Sum.inr (e₂.toEquiv ⟨b, by simpa using hp⟩).val = q :=
          congrArg Subtype.val hgp
        have hd : (e₂.toEquiv ⟨b, by simpa using hp⟩).val = d :=
          Sum.inr.inj (hq_eq.trans hqd)
        exact ⟨e₂.toEquiv ⟨b, by simpa using hp⟩,
          ⟨⟨b, by simpa using hp⟩, ⟨⟨Sum.inr b, hp⟩, hI, rfl⟩, rfl⟩, hd⟩
    · rintro ⟨_, ⟨⟨b, hb⟩, ⟨⟨p, hp⟩, hI, hpb⟩, rfl⟩, rfl⟩
      have hpb' : p = Sum.inr b := hpb
      subst hpb'
      exact ⟨g ⟨Sum.inr b, hp⟩, ⟨⟨Sum.inr b, hp⟩, hI, rfl⟩, rfl⟩
  rw [sum_indep_iff, sum_indep_iff, himg1, himg2, e₁.indep_image_iff hsub1,
    e₂.indep_image_iff hsub2]

private def sigmaUnifSumIso (k₁ k₂ : ℕ) :
    ((Matroid.sigma fun _ : Fin k₁ ↦ unif 1 2).sum
      (Matroid.sigma fun _ : Fin k₂ ↦ unif 1 2)).Iso
      (Matroid.sigma fun _ : Fin (k₁ + k₂) ↦ unif 1 2) := by
  let f : ((i : Fin k₁) × Fin 2) ⊕ ((j : Fin k₂) × Fin 2) ≃ ((k : Fin (k₁ + k₂)) × Fin 2) :=
    { toFun := Sum.elim (fun ⟨i, x⟩ ↦ ⟨finSumFinEquiv (Sum.inl i), x⟩)
        (fun ⟨j, x⟩ ↦ ⟨finSumFinEquiv (Sum.inr j), x⟩)
      invFun := fun ⟨k, x⟩ ↦
        Sum.elim (fun i ↦ Sum.inl ⟨i, x⟩) (fun j ↦ Sum.inr ⟨j, x⟩) (finSumFinEquiv.symm k)
      left_inv := fun p ↦ by
        cases p with
        | inl p => rcases p with ⟨i, x⟩; simp
        | inr q => rcases q with ⟨j, x⟩; simp
      right_inv := fun ⟨k, x⟩ ↦ by
        obtain ⟨s, hs⟩ := finSumFinEquiv.surjective k
        subst hs
        cases s <;> simp }
  have hmap : ((Matroid.sigma fun _ : Fin k₁ ↦ unif 1 2).sum
      (Matroid.sigma fun _ : Fin k₂ ↦ unif 1 2)).mapEquiv f =
      Matroid.sigma (fun _ : Fin (k₁ + k₂) ↦ unif 1 2) := by
    refine ext_indep (by ext k; simp) fun I _ ↦ ?_
    rw [mapEquiv_indep_iff, sum_indep_iff, sigma_indep_iff, sigma_indep_iff, sigma_indep_iff]
    have h1 : ∀ i : Fin k₁, Sigma.mk i ⁻¹' (Sum.inl ⁻¹' (f.symm '' I)) =
        Sigma.mk (finSumFinEquiv (Sum.inl i)) ⁻¹' I := fun i ↦ by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨⟨k, y⟩, hy, hEq⟩
        have hk : k = finSumFinEquiv (Sum.inl i) ∧ y = x := by
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
          cases s with
          | inl i' =>
            simp only [f, Equiv.coe_fn_symm_mk, Sum.elim_inl, Equiv.symm_apply_apply,
              Sum.inl.injEq, Sigma.mk.inj_iff] at hEq
            exact ⟨congrArg (finSumFinEquiv ∘ Sum.inl) hEq.1, eq_of_heq hEq.2⟩
          | inr j' => simp [f] at hEq
        exact hk.1 ▸ hk.2 ▸ hy
      · intro hx
        exact ⟨⟨finSumFinEquiv (Sum.inl i), x⟩, hx, by simp [f]⟩
    have h2 : ∀ j : Fin k₂, Sigma.mk j ⁻¹' (Sum.inr ⁻¹' (f.symm '' I)) =
        Sigma.mk (finSumFinEquiv (Sum.inr j)) ⁻¹' I := fun j ↦ by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨⟨k, y⟩, hy, hEq⟩
        have hk : k = finSumFinEquiv (Sum.inr j) ∧ y = x := by
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
          cases s with
          | inl i' => simp [f] at hEq
          | inr j' =>
            simp only [f, Equiv.coe_fn_symm_mk, Sum.elim_inr, Equiv.symm_apply_apply,
              Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
            exact ⟨congrArg (finSumFinEquiv ∘ Sum.inr) hEq.1, eq_of_heq hEq.2⟩
        exact hk.1 ▸ hk.2 ▸ hy
      · intro hx
        exact ⟨⟨finSumFinEquiv (Sum.inr j), x⟩, hx, by simp [f]⟩
    simp_rw [h1, h2]
    constructor
    · rintro ⟨hi, hj⟩ k
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      cases s with
      | inl i => exact hi i
      | inr j => exact hj j
    · intro h
      exact ⟨fun i ↦ h _, fun j ↦ h _⟩
  exact Iso.ofEquiv hmap

/-- Direct sums of `U_{1, 2}` are closed under `Matroid.sum`. -/
theorem IsDirectSumUnifOneTwo.sum {M : Matroid α} {N : Matroid β}
    (hM : M.IsDirectSumUnifOneTwo) (hN : N.IsDirectSumUnifOneTwo) :
    (M.sum N).IsDirectSumUnifOneTwo := by
  obtain ⟨k₁, ⟨e₁⟩⟩ := hM
  obtain ⟨k₂, ⟨e₂⟩⟩ := hN
  exact ⟨k₁ + k₂, ⟨(e₁.sum e₂).trans (sigmaUnifSumIso k₁ k₂)⟩⟩

/-- Every direct sum of copies of `U_{1, 2}` is a finite matroid. -/
theorem IsDirectSumUnifOneTwo.finite {M : Matroid α} (hM : M.IsDirectSumUnifOneTwo) : M.Finite := by
  obtain ⟨k, ⟨e⟩⟩ := hM
  have hE : M.E = e.symm.image (Matroid.sigma fun _ : Fin k ↦ unif 1 2).E :=
    e.symm.image_ground.symm
  refine ⟨?_⟩
  rw [hE, Iso.image_def]
  have hfin : (Matroid.sigma fun _ : Fin k ↦ unif 1 2).E.Finite := Matroid.ground_finite _
  exact (hfin.preimage Subtype.coe_injective.injOn |>.image _).image _

/-- Every direct sum of copies of `U_{1, 2}` is loopless. -/
theorem IsDirectSumUnifOneTwo.loopless {M : Matroid α} (hM : M.IsDirectSumUnifOneTwo) :
    M.Loopless := by
  obtain ⟨k, ⟨e⟩⟩ := hM
  rw [e.loopless_iff, sigma_loopless_iff]
  intro _
  rw [unif_loopless_iff]
  exact Or.inr zero_lt_one

/-- `Matroid.IsDirectSumUnifOneTwo` is self-dual: `M✶` is a direct sum of `U_{1, 2}` if and only
if `M` is. -/
theorem isDirectSumUnifOneTwo_dual_iff {M : Matroid α} :
    M✶.IsDirectSumUnifOneTwo ↔ M.IsDirectSumUnifOneTwo := by
  have hself : (unif 1 2)✶ = unif 1 2 := unif_dual_eq (by omega)
  have hsig : ∀ k : ℕ, (Matroid.sigma fun _ : Fin k ↦ unif 1 2)✶ =
      Matroid.sigma fun _ : Fin k ↦ unif 1 2 := fun k ↦ by
    rw [sigma_dual_eq]
    simp [hself]
  constructor
  · rintro ⟨k, ⟨e⟩⟩
    have e' : M✶✶.Iso (Matroid.sigma fun _ : Fin k ↦ unif 1 2)✶ := e.dual
    rw [dual_dual, hsig k] at e'
    exact ⟨k, ⟨e'⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    have e' : M✶.Iso (Matroid.sigma fun _ : Fin k ↦ unif 1 2)✶ := e.dual
    rw [hsig k] at e'
    exact ⟨k, ⟨e'⟩⟩

/-- Every direct sum of copies of `U_{1, 2}` is coloopless. -/
theorem IsDirectSumUnifOneTwo.dual_loopless {M : Matroid α} (hM : M.IsDirectSumUnifOneTwo) :
    M✶.Loopless :=
  (isDirectSumUnifOneTwo_dual_iff.mpr hM).loopless

private lemma sigma_unif_one_two_rank (k : ℕ) :
    (Matroid.sigma fun _ : Fin k ↦ unif 1 2).rank = k := by
  let B : Set ((i : Fin k) × Fin 2) := Set.range fun i : Fin k ↦ ⟨i, (0 : Fin 2)⟩
  have hB : (Matroid.sigma fun _ : Fin k ↦ unif 1 2).IsBase B := by
    rw [sigma_isBase_iff]
    intro i
    rw [unif_isBase_iff (by omega)]
    have hpre : Sigma.mk i ⁻¹' B = {(0 : Fin 2)} := by
      ext x
      simp only [B, mem_preimage, mem_range, Sigma.mk.inj_iff, mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl, hEq⟩
        simp only [heq_eq_eq] at hEq
        exact hEq.symm
      · rintro rfl
        exact ⟨i, rfl, HEq.rfl⟩
    rw [hpre, encard_singleton, Nat.cast_one]
  rw [← hB.ncard_eq_rank]
  have hinj : Function.Injective (fun i : Fin k ↦ (⟨i, (0 : Fin 2)⟩ : (i : Fin k) × Fin 2)) :=
    fun i₁ i₂ h ↦ congr_arg Sigma.fst h
  rw [ncard_range_of_injective hinj, Nat.card_fin]

private lemma sigma_unif_one_two_ncard (k : ℕ) :
    (Matroid.sigma fun _ : Fin k ↦ unif 1 2).E.ncard = 2 * k := by
  have hE : (Matroid.sigma fun _ : Fin k ↦ unif 1 2).E = univ := by ext; simp
  rw [hE, ncard_univ, Nat.card_sigma]
  simp [mul_comm]

/-- A direct sum of copies of `U_{1, 2}` satisfies `M.E.ncard = 2 * M.rank`. -/
theorem IsDirectSumUnifOneTwo.ncard_ground_eq_two_mul_rank {M : Matroid α}
    (hM : M.IsDirectSumUnifOneTwo) : M.E.ncard = 2 * M.rank := by
  obtain ⟨k, ⟨e⟩⟩ := hM
  rw [e.rank_eq, ← e.ncard_image Subset.rfl, e.image_ground,
    sigma_unif_one_two_rank, sigma_unif_one_two_ncard]

/-- The Tutte polynomial of a direct sum of copies of `U_{1, 2}` is `(x + y) ^ M.rank`. -/
theorem IsDirectSumUnifOneTwo.tuttePoly_eq {M : Matroid α} (hM : M.IsDirectSumUnifOneTwo) :
    M.tuttePoly = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ M.rank := by
  obtain ⟨k, ⟨e⟩⟩ := hM
  have hu : (unif 1 2).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [unif_tuttePoly_eq (by omega) (by omega)]
    simp
  rw [e.tuttePoly_eq, e.rank_eq, sigma_unif_one_two_rank, sigma_tuttePoly, hu,
    Finset.prod_const, Finset.card_fin]

/-- A direct sum of copies of `U_{1, 2}` achieves equality in the Merino–Welsh inequality. -/
theorem IsDirectSumUnifOneTwo.merinoWelsh_eq {M : Matroid α} (hM : M.IsDirectSumUnifOneTwo) :
    MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
      2 * MvPolynomial.eval ![1, 1] M.tuttePoly := by
  rw [hM.tuttePoly_eq]
  simp only [map_pow, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_zero, zero_add]
  norm_num
  ring

/-- Every direct sum of copies of `U_{1, 2}` satisfies `Matroid.MerinoWelshIneq`. -/
theorem IsDirectSumUnifOneTwo.merinoWelshIneq {M : Matroid α} (hM : M.IsDirectSumUnifOneTwo) :
    M.MerinoWelshIneq := by
  rw [merinoWelshIneq_iff, hM.merinoWelsh_eq]

/-- Taking the direct sum with a direct sum of copies of `U_{1, 2}` preserves
`Matroid.MerinoWelshIneq`. -/
theorem IsDirectSumUnifOneTwo.merinoWelshIneq_sum {M : Matroid α} {N : Matroid β} [M.Finite]
    (hM : M.MerinoWelshIneq) (hN : N.IsDirectSumUnifOneTwo) :
    (M.sum N).MerinoWelshIneq := by
  have : N.Finite := hN.finite
  rw [merinoWelshIneq_iff, sum_tuttePoly]
  rw [merinoWelshIneq_iff] at hM
  rw [hN.tuttePoly_eq]
  simp only [map_mul, map_pow, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add]
  norm_num
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ N.rank := by positivity
  calc 2 * (MvPolynomial.eval ![1, 1] M.tuttePoly * 2 ^ N.rank)
      = (2 * MvPolynomial.eval ![1, 1] M.tuttePoly) * 2 ^ N.rank := by ring
    _ ≤ (MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly) *
        2 ^ N.rank := mul_le_mul_of_nonneg_right hM hpos
    _ = MvPolynomial.eval ![2, 0] M.tuttePoly * 2 ^ N.rank +
        MvPolynomial.eval ![0, 2] M.tuttePoly * 2 ^ N.rank := by ring

end DirectSumUnifOneTwo

/-! ### 3. Unconditional Low-Rank and Boundary-Rank Merino–Welsh Theorems -/

section LowRankCases

variable {α : Type*} {M : Matroid α}

/-- Every finite rank-`0` matroid satisfies `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_rank_eq_zero [M.Finite] (hr : M.rank = 0) : M.MerinoWelshIneq := by
  rw [merinoWelshIneq_iff, tuttePoly_of_rank_eq_zero hr]
  simp only [map_pow, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, mul_one]
  cases hcard : M.E.ncard with
  | zero => simp
  | succ n =>
    rw [zero_pow (Nat.succ_ne_zero n), zero_add]
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ 1 := by norm_num
    exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n))

/-- Every finite full-rank matroid (`M.rank = M.E.ncard`) satisfies `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_rank_eq_ncard [M.Finite] (hr : M.rank = M.E.ncard) :
    M.MerinoWelshIneq := by
  have hdr : M✶.rank = 0 := by
    have hsum := M.rank_add_dual_rank
    omega
  exact (merinoWelshIneq_dual_iff M).mp (merinoWelshIneq_of_rank_eq_zero hdr)

private lemma two_add_sum_Icc_two_pow (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) + ∑ j ∈ Finset.Icc 1 (n - 1), (2 : ℤ) ^ j = (2 : ℤ) ^ n := by
  have hgeom : ∑ j ∈ Finset.range n, (2 : ℤ) ^ j = (2 : ℤ) ^ n - 1 := by
    have h := geom_sum_mul (2 : ℤ) n
    linarith
  have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp
  rw [hsplit, Finset.sum_insert h0, pow_zero] at hgeom
  linarith

private lemma two_mul_le_two_pow_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℤ) ≤ (2 : ℤ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℤ) ≤ (2 : ℤ) ^ k :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k))
    push_cast
    rw [pow_succ']
    linarith

private lemma two_mul_lt_two_pow_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℤ) < (2 : ℤ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℤ) < (2 : ℤ) ^ k :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ k))
    push_cast
    rw [pow_succ']
    linarith

private lemma loopless_rank_eq_one_isIso [M.Finite] [M.Loopless]
    (hr : M.rank = 1) : M.IsIso (unif 1 M.E.ncard) := by
  have hM : M = unifOn M.E 1 :=
    eq_unifOn_of_loopless_rank_eq_one (loopless_iff_forall_not_isLoop.mp ‹M.Loopless›) hr
  have h := unifOn_isIso_unif M.ground_finite 1
  rwa [← hM] at h

private lemma two_le_ncard_of_rank_eq_one [M.Finite] [M.Loopless] [M✶.Loopless]
    (hr : M.rank = 1) : 2 ≤ M.E.ncard := by
  have hle : M.rank ≤ M.E.ncard := by rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  obtain ⟨hiso⟩ := loopless_rank_eq_one_isIso hr
  by_contra hlt
  have h1 : M.E.ncard = 1 := by omega
  rw [h1] at hiso
  have hd_ll : (unif 1 1)✶.Loopless := hiso.dual.loopless_iff.mp ‹M✶.Loopless›
  exact unif_one_one_isColoop.2 hd_ll

private lemma eval_unif_one_sum_eq {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.eval ![2, 0] (unif 1 n).tuttePoly +
        MvPolynomial.eval ![0, 2] (unif 1 n).tuttePoly = (2 : ℤ) ^ n ∧
      MvPolynomial.eval ![1, 1] (unif 1 n).tuttePoly = n := by
  have h20 : MvPolynomial.eval ![2, 0] (unif 1 n).tuttePoly = 2 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
    simp
  have h02 : MvPolynomial.eval ![0, 2] (unif 1 n).tuttePoly =
      ∑ j ∈ Finset.Icc 1 (n - 1), (2 : ℤ) ^ j := by
    rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_left (by omega) (by omega),
      unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show n - (n - 1) - 1 = 0 by omega, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have h11 : MvPolynomial.eval ![1, 1] (unif 1 n).tuttePoly = n := by
    rw [unif_eval_one_one_tuttePoly (by omega), Nat.choose_one_right]
  refine ⟨?_, h11⟩
  rw [h20, h02]
  exact two_add_sum_Icc_two_pow n (by omega)

/-- Every finite loopless and coloopless matroid of rank `1` satisfies `Matroid.MerinoWelshIneq`.
-/
theorem merinoWelshIneq_of_rank_eq_one (M : Matroid α) [M.Finite] [M.Loopless] [M✶.Loopless]
    (hr : M.rank = 1) : M.MerinoWelshIneq := by
  have hn : 2 ≤ M.E.ncard := two_le_ncard_of_rank_eq_one hr
  obtain ⟨hiso⟩ := loopless_rank_eq_one_isIso hr
  obtain ⟨hsum, h11⟩ := eval_unif_one_sum_eq hn
  rw [merinoWelshIneq_iff, hiso.tuttePoly_eq, hsum, h11]
  exact two_mul_le_two_pow_of_two_le hn

/-- For a finite loopless and coloopless matroid of rank `1`, equality holds in the Merino–Welsh
inequality if and only if `M` is a direct sum of `U_{1, 2}` (in fact isomorphic to `U_{1, 2}`). -/
theorem merinoWelsh_eq_iff_isDirectSumUnifOneTwo_of_rank_eq_one (M : Matroid α) [M.Finite]
    [M.Loopless] [M✶.Loopless] (hr : M.rank = 1) :
    (MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
      2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo := by
  refine ⟨fun hEq ↦ ?_, fun hD ↦ hD.merinoWelsh_eq⟩
  have hn : 2 ≤ M.E.ncard := two_le_ncard_of_rank_eq_one hr
  obtain ⟨hiso⟩ := loopless_rank_eq_one_isIso hr
  obtain ⟨hsum, h11⟩ := eval_unif_one_sum_eq hn
  rw [hiso.tuttePoly_eq, hsum, h11] at hEq
  have hn2 : M.E.ncard = 2 := by
    by_contra hne
    have hlt := two_mul_lt_two_pow_of_three_le (by omega : 3 ≤ M.E.ncard)
    omega
  rw [hn2] at hiso
  exact (hiso.isDirectSumUnifOneTwo_iff).mpr isDirectSumUnifOneTwo_unif_one_two

/-- Every finite loopless and coloopless matroid of corank `1` (`M.rank + 1 = M.E.ncard`)
satisfies `Matroid.MerinoWelshIneq`. -/
theorem merinoWelshIneq_of_rank_add_one_eq_ncard (M : Matroid α) [M.Finite] [M.Loopless]
    [M✶.Loopless] (hr : M.rank + 1 = M.E.ncard) : M.MerinoWelshIneq := by
  have hdr : M✶.rank = 1 := by
    have hsum := M.rank_add_dual_rank
    omega
  have _ : M✶✶.Loopless := by simpa [dual_dual] using ‹M.Loopless›
  exact (merinoWelshIneq_dual_iff M).mp (merinoWelshIneq_of_rank_eq_one M✶ hdr)

/-- For a finite loopless and coloopless matroid of corank `1`, equality holds in the Merino–Welsh
inequality if and only if `M` is a direct sum of `U_{1, 2}`. -/
theorem merinoWelsh_eq_iff_isDirectSumUnifOneTwo_of_rank_add_one_eq_ncard (M : Matroid α)
    [M.Finite] [M.Loopless] [M✶.Loopless] (hr : M.rank + 1 = M.E.ncard) :
    (MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
      2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo := by
  have hdr : M✶.rank = 1 := by
    have hsum := M.rank_add_dual_rank
    omega
  have _ : M✶✶.Loopless := by simpa [dual_dual] using ‹M.Loopless›
  have h := merinoWelsh_eq_iff_isDirectSumUnifOneTwo_of_rank_eq_one M✶ hdr
  rw [eval_tuttePoly_dual, eval_tuttePoly_dual, eval_tuttePoly_dual, add_comm,
    isDirectSumUnifOneTwo_dual_iff] at h
  exact h

end LowRankCases

/-! ### 4. The Canonical Merino–Welsh Conjecture and Sharpness Witnesses -/

section ConjectureAndWitnesses

/-- **Merino–Welsh Conjecture** (additive form; Chávez-Lomelí, Merino, Noble, and Ramírez-Ibáñez,
*European J. Combin.* 32 (2011), 422–433; Kung, *Adv. in Appl. Math.* 164 (2025), 102866): every
finite loopless and coloopless matroid `M` satisfies `T_M(2, 0) + T_M(0, 2) ≥ 2 * T_M(1, 1)`, with
equality if and only if `M` is a direct sum of copies of `U_{1, 2}`. Formulated canonically on
`Matroid (Fin n)`; see `Matroid.merinoWelshConjecture_iff` for the universe-polymorphic
equivalence. -/
def MerinoWelshConjecture : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.Loopless → M✶.Loopless →
    M.MerinoWelshIneq ∧
      ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
        2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo)

/-- Unfolded definition of `Matroid.MerinoWelshConjecture`. -/
lemma merinoWelshConjecture_def :
    MerinoWelshConjecture =
      ∀ (n : ℕ) (M : Matroid (Fin n)), M.Loopless → M✶.Loopless →
        M.MerinoWelshIneq ∧
          ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
            2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo) := rfl

/-- Characterization of `Matroid.MerinoWelshConjecture` over `Matroid (Fin n)`. -/
@[simp, grind =] lemma merinoWelshConjecture_iff_fin :
    MerinoWelshConjecture ↔
      ∀ (n : ℕ) (M : Matroid (Fin n)), M.Loopless → M✶.Loopless →
        M.MerinoWelshIneq ∧
          ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
            2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo) := Iff.rfl

/-- Universe-polymorphic characterization of `Matroid.MerinoWelshConjecture` across arbitrary
finite matroids. -/
theorem merinoWelshConjecture_iff.{u} :
    MerinoWelshConjecture ↔
      ∀ (α : Type u) (M : Matroid α) [M.Finite] [M.Loopless] [M✶.Loopless],
        M.MerinoWelshIneq ∧
          ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
            2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo) := by
  refine ⟨fun h α M _ _ _ ↦ ?_, fun h n M hM hMd ↦ ?_⟩
  · obtain ⟨n, N, _, ⟨e⟩⟩ := exists_iso_fin_univ M
    have hN : N.Loopless := e.loopless_iff.mp ‹M.Loopless›
    have hNd : N✶.Loopless := e.dual.loopless_iff.mp ‹M✶.Loopless›
    obtain ⟨hineq, heq⟩ := h n N hN hNd
    refine ⟨e.merinoWelshIneq_iff.mpr hineq, ?_⟩
    rw [e.tuttePoly_eq, e.isDirectSumUnifOneTwo_iff]
    exact heq
  · let M' : Matroid (ULift.{u} (Fin n)) := M.mapEquiv Equiv.ulift.symm
    let e : M.Iso M' := Iso.ofEquiv rfl
    have hM' : M'.Loopless := e.loopless_iff.mp hM
    have hM'd : M'✶.Loopless := e.dual.loopless_iff.mp hMd
    obtain ⟨hineq, heq⟩ := h (ULift.{u} (Fin n)) M'
    refine ⟨e.merinoWelshIneq_iff.mpr hineq, ?_⟩
    rw [e.tuttePoly_eq, e.isDirectSumUnifOneTwo_iff]
    exact heq

/-- Universe-polymorphic elimination of `Matroid.MerinoWelshConjecture`. -/
theorem MerinoWelshConjecture.holds.{u} (h : MerinoWelshConjecture) {α : Type u} (M : Matroid α)
    [M.Finite] [M.Loopless] [M✶.Loopless] :
    M.MerinoWelshIneq ∧
      ((MvPolynomial.eval ![2, 0] M.tuttePoly + MvPolynomial.eval ![0, 2] M.tuttePoly =
        2 * MvPolynomial.eval ![1, 1] M.tuttePoly) ↔ M.IsDirectSumUnifOneTwo) :=
  merinoWelshConjecture_iff.{u}.mp h α M

/-- Positive strict witness: `unif 2 4` satisfies the Merino–Welsh inequality strictly (`12 < 16`)
and is not a direct sum of `U_{1, 2}`. -/
theorem unif_two_four_merinoWelshIneq :
    (unif 2 4).MerinoWelshIneq ∧
      2 * MvPolynomial.eval ![1, 1] (unif 2 4).tuttePoly <
        MvPolynomial.eval ![2, 0] (unif 2 4).tuttePoly +
          MvPolynomial.eval ![0, 2] (unif 2 4).tuttePoly ∧
      ¬ (unif 2 4).IsDirectSumUnifOneTwo := by
  have h20 : MvPolynomial.eval ![2, 0] (unif 2 4).tuttePoly = 8 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_two_four_aeval_tuttePoly]
    norm_num
  have h02 : MvPolynomial.eval ![0, 2] (unif 2 4).tuttePoly = 8 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_two_four_aeval_tuttePoly]
    norm_num
  have h11 : MvPolynomial.eval ![1, 1] (unif 2 4).tuttePoly = 6 := by
    rw [← MvPolynomial.aeval_eq_eval, unif_two_four_aeval_tuttePoly]
    norm_num
  refine ⟨by rw [merinoWelshIneq_iff, h20, h02, h11]; norm_num,
    by rw [h20, h02, h11]; norm_num, fun hD ↦ ?_⟩
  have heq := hD.merinoWelsh_eq
  rw [h20, h02, h11] at heq
  norm_num at heq

/-- Positive equality witness: the direct sum of two copies of `U_{1, 2}` is loopless,
coloopless, and achieves exact equality `4 + 4 = 2 * 4` in the Merino–Welsh inequality. -/
theorem sigma_fin_two_unif_one_two_merinoWelsh :
    (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).Loopless ∧
      (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2)✶.Loopless ∧
      (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).IsDirectSumUnifOneTwo ∧
      (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).MerinoWelshIneq ∧
      MvPolynomial.eval ![2, 0] (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).tuttePoly +
        MvPolynomial.eval ![0, 2] (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).tuttePoly =
        2 * MvPolynomial.eval ![1, 1] (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).tuttePoly :=
  have hD : (Matroid.sigma fun _ : Fin 2 ↦ unif 1 2).IsDirectSumUnifOneTwo :=
    isDirectSumUnifOneTwo_sigma 2
  ⟨hD.loopless, hD.dual_loopless, hD, hD.merinoWelshIneq, hD.merinoWelsh_eq⟩

/-- Empty-matroid boundary witness: `emptyOn (Fin 0)` is loopless, coloopless, a `0`-fold direct
sum of `U_{1, 2}`, and attains equality `1 + 1 = 2 * 1`. -/
theorem emptyOn_merinoWelsh_eq :
    (emptyOn (Fin 0)).Loopless ∧
      (emptyOn (Fin 0))✶.Loopless ∧
      (emptyOn (Fin 0)).IsDirectSumUnifOneTwo ∧
      (emptyOn (Fin 0)).MerinoWelshIneq ∧
      MvPolynomial.eval ![2, 0] (emptyOn (Fin 0)).tuttePoly +
        MvPolynomial.eval ![0, 2] (emptyOn (Fin 0)).tuttePoly =
        2 * MvPolynomial.eval ![1, 1] (emptyOn (Fin 0)).tuttePoly := by
  have hD : (emptyOn (Fin 0)).IsDirectSumUnifOneTwo := isDirectSumUnifOneTwo_empty rfl
  exact ⟨hD.loopless, hD.dual_loopless, hD, hD.merinoWelshIneq, hD.merinoWelsh_eq⟩

/-- Sharpness witness for `M.Loopless`: `(unif 2 3).sum (unif 0 1)` is coloopless (`M✶.Loopless`),
has a loop, and violates `MerinoWelshIneq` (`0 + 4 < 2 * 3`). -/
theorem not_merinoWelshIneq_sum_unif_two_three_zero_one :
    ((unif 2 3).sum (unif 0 1))✶.Loopless ∧
      ¬ ((unif 2 3).sum (unif 0 1)).Loopless ∧
      ¬ ((unif 2 3).sum (unif 0 1)).MerinoWelshIneq := by
  have hdll : ((unif 2 3).sum (unif 0 1))✶.Loopless := by
    rw [sum_dual_eq, sum_loopless_iff, unif_dual_loopless_iff (by omega),
      unif_dual_loopless_iff (by omega)]
    omega
  have hnll : ¬ ((unif 2 3).sum (unif 0 1)).Loopless := by
    rw [sum_loopless_iff]
    rintro ⟨_, h0⟩
    exact unif_zero_one_isLoop.2 h0
  have hnMW : ¬ ((unif 2 3).sum (unif 0 1)).MerinoWelshIneq := by
    rw [merinoWelshIneq_iff, sum_tuttePoly]
    have h23_20 : MvPolynomial.eval ![2, 0] (unif 2 3).tuttePoly = 6 := by
      rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_right (by omega) (by omega),
        show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num
    have h23_02 : MvPolynomial.eval ![0, 2] (unif 2 3).tuttePoly = 2 := by
      rw [← MvPolynomial.aeval_eq_eval, unif_aeval_tuttePoly_zero_left (by omega) (by omega),
        unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
      simp
    have h23_11 : MvPolynomial.eval ![1, 1] (unif 2 3).tuttePoly = 3 := by
      rw [unif_eval_one_one_tuttePoly (by omega)]
      norm_num
    have h01_20 : MvPolynomial.eval ![2, 0] (unif 0 1).tuttePoly = 0 := by
      rw [unif_zero_tuttePoly]
      simp
    have h01_02 : MvPolynomial.eval ![0, 2] (unif 0 1).tuttePoly = 2 := by
      rw [unif_zero_tuttePoly]
      simp
    have h01_11 : MvPolynomial.eval ![1, 1] (unif 0 1).tuttePoly = 1 := by
      rw [unif_zero_tuttePoly]
      simp
    simp only [map_mul, h23_20, h23_02, h23_11, h01_20, h01_02, h01_11]
    omega
  exact ⟨hdll, hnll, hnMW⟩

/-- Sharpness witness for `M✶.Loopless`: `(unif 1 3).sum (unif 1 1)` is loopless, has a
coloop, and violates `MerinoWelshIneq` (`4 + 0 < 2 * 3`). -/
theorem not_merinoWelshIneq_sum_unif_one_three_one_one :
    ((unif 1 3).sum (unif 1 1)).Loopless ∧
      ¬ ((unif 1 3).sum (unif 1 1))✶.Loopless ∧
      ¬ ((unif 1 3).sum (unif 1 1)).MerinoWelshIneq := by
  have hll : ((unif 1 3).sum (unif 1 1)).Loopless := by
    rw [sum_loopless_iff, unif_loopless_iff, unif_loopless_iff]
    omega
  have hndll : ¬ ((unif 1 3).sum (unif 1 1))✶.Loopless := by
    rw [sum_dual_eq, sum_loopless_iff]
    rintro ⟨_, h1⟩
    exact unif_one_one_isColoop.2 h1
  have hnMW : ¬ ((unif 1 3).sum (unif 1 1)).MerinoWelshIneq := by
    have hiso : ((unif 1 3).sum (unif 1 1))✶.IsIso ((unif 2 3).sum (unif 0 1)) := by
      rw [sum_dual_eq, unif_dual_eq (by omega), unif_dual_eq (by omega)]
    rw [← merinoWelshIneq_dual_iff, hiso.some.merinoWelshIneq_iff]
    exact not_merinoWelshIneq_sum_unif_two_three_zero_one.2.2
  exact ⟨hll, hndll, hnMW⟩

end ConjectureAndWitnesses

end Matroid
