module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.Radical
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Hasse–Schmidt Wronskian Divisibility, Minor Invariance, and Polynomial GCD Extraction

This module establishes universal divisibility, degree, and minor-invariance properties of
Hasse–Schmidt Wronskians over commutative rings and fields, together with squarefree radical
normalization invariance and greatest-common-divisor extraction in univariate polynomial rings
`K[X]`. All results in this module are proved under standard Lean axioms:

1. **Hasse–Schmidt divisibility and Wronskian degree bounds**
   (`Polynomial.hasseDeriv_dvd_pow_sub`, `Polynomial.pow_sum_sub_choose_two_dvd_hasseWronskian`,
   `Polynomial.natDegree_hasseWronskian_add_choose_two_le_sum`): over any commutative ring `R`,
   `q ^ a ∣ g` implies `q ^ (a - j) ∣ hasseDeriv j g`, yielding column-wise prime-power
   divisibility `q ^ ((∑ l, e l) - m.choose 2) ∣ hasseWronskian g` and the degree bound
   `(hasseWronskian g).natDegree + m.choose 2 ≤ ∑ l, (g l).natDegree` whenever
   `hasseWronskian g ≠ 0`.
2. **Minor invariance and nonvanishing for zero-sum families**
   (`Polynomial.associated_hasseWronskian_succAbove_of_sum_eq_zero`,
   `Polynomial.ne_zero_of_sum_eq_zero_of_hasseWronskian_ne_zero`,
   `Polynomial.linearIndependent_succAbove_of_sum_eq_zero_of_finrank`,
   `Polynomial.ne_zero_of_sum_eq_zero_of_finrank`): for any zero-sum `(m + 1)`-tuple over `R[X]`,
   all `m × m` minor Hasse Wronskians `hasseWronskian (p ∘ r.succAbove)` are associated; over a
   field `K`, either a nonvanishing minor Wronskian or maximal span dimension `n` forces omitted
   subtuples to be linearly independent and every summand to be nonzero.
3. **Radical degree invariance and polynomial GCD extraction**
   (`Polynomial.natDegree_radical_congr`, `Polynomial.exists_mul_ideal_span_eq_top`,
   `Polynomial.ideal_span_range_eq_top_iff_forall_isUnit_of_dvd`): over a field `K`,
   `(radical f).natDegree` is independent of the choice of `NormalizationMonoid K[X]` instance,
   every family `p : ι → K[X]` with a nonzero member factors through a nonzero greatest common
   divisor leaving a setwise coprime cofactor family generating `⊤`, and `Ideal.span (Set.range p)
   = ⊤` holds if and only if every common divisor of all `p i` is a unit in `K[X]`.

## Main declarations

* `Polynomial.hasseDeriv_dvd_pow_sub`
* `Polynomial.pow_sum_sub_choose_two_dvd_hasseWronskian`
* `Polynomial.natDegree_hasseWronskian_add_choose_two_le_sum`
* `Polynomial.associated_hasseWronskian_succAbove_of_sum_eq_zero`
* `Polynomial.ne_zero_of_sum_eq_zero_of_hasseWronskian_ne_zero`
* `Polynomial.linearIndependent_succAbove_of_sum_eq_zero_of_finrank`
* `Polynomial.ne_zero_of_sum_eq_zero_of_finrank`
* `Polynomial.natDegree_radical_congr`
* `Polynomial.exists_mul_ideal_span_eq_top`
* `Polynomial.ideal_span_range_eq_top_iff_forall_isUnit_of_dvd`

## References

* Alexandru Crăciun, *Linear independence of powers for polynomials*, arXiv:2507.10163 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

section HasseWronskianDivisibility

/-- If `q ^ a ∣ g` in `R[X]` over a commutative ring `R`, then the `j`-th Hasse derivative
`hasseDeriv j g` is divisible by `q ^ (a - j)`. -/
theorem hasseDeriv_dvd_pow_sub {R : Type*} [CommRing R] (q g : R[X]) {a : ℕ} (j : ℕ)
    (hg : q ^ a ∣ g) : q ^ (a - j) ∣ hasseDeriv j g := by
  induction a generalizing j g with
  | zero => simp
  | succ a ih =>
    rcases j with _ | j
    · simpa using hg
    · obtain ⟨g', rfl⟩ := hg
      have heq : q ^ (a + 1) * g' = q * (q ^ a * g') := by ring
      rw [heq, hasseDeriv_mul]
      refine Finset.dvd_sum fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rcases x with ⟨x₁, x₂⟩
      dsimp only at hx ⊢
      rcases x₁ with _ | x₁
      · rw [zero_add] at hx
        subst hx
        simp only [hasseDeriv_zero']
        have ih1 := ih (q ^ a * g') (j + 1) (dvd_mul_right (q ^ a) g')
        rcases le_or_gt (j + 1) a with hle | hlt
        · have hexp : (a + 1) - (j + 1) = 1 + (a - (j + 1)) := by omega
          rw [hexp, pow_add, pow_one]
          exact mul_dvd_mul_left q ih1
        · have hzero : (a + 1) - (j + 1) = 0 := by omega
          rw [hzero, pow_zero]
          exact one_dvd _
      · have ih2 := ih (q ^ a * g') x₂ (dvd_mul_right (q ^ a) g')
        have hexp : (a + 1) - (j + 1) ≤ a - x₂ := by omega
        exact dvd_mul_of_dvd_right ((pow_dvd_pow q hexp).trans ih2) _

/-- If `q ^ (e l) ∣ g l` for each column `l : Fin m`, then
`q ^ ((∑ l, e l) - m.choose 2) ∣ hasseWronskian g`. -/
theorem pow_sum_sub_choose_two_dvd_hasseWronskian {R : Type*} [CommRing R] {m : ℕ}
    (q : R[X]) (g : Fin m → R[X]) (e : Fin m → ℕ) (hg : ∀ l, q ^ e l ∣ g l) :
    q ^ ((∑ l, e l) - m.choose 2) ∣ hasseWronskian g := by
  rw [hasseWronskian_def, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have hterm : q ^ (∑ l : Fin m, (e l - (σ l : ℕ))) ∣ ∏ l : Fin m, hasseDeriv (σ l) (g l) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun l _ ↦
      hasseDeriv_dvd_pow_sub q (g l) (σ l) (hg l)
  refine (pow_dvd_pow q ?_).trans hterm
  have hsum_sig : ∑ l : Fin m, (σ l : ℕ) = m.choose 2 := by
    rw [Equiv.sum_comp σ (fun l : Fin m ↦ (l : ℕ)), Fin.sum_univ_eq_sum_range (fun x ↦ x) m,
      Finset.sum_range_id, Nat.choose_two_right]
  have hle : ((∑ l : Fin m, e l : ℕ) : ℤ) - (m.choose 2 : ℤ) ≤
      ((∑ l : Fin m, (e l - (σ l : ℕ)) : ℕ) : ℤ) := by
    rw [← hsum_sig, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun l _ ↦ by omega
  omega

/-- Over any commutative ring `R`, a nonvanishing `m × m` Hasse Wronskian satisfies
`(hasseWronskian g).natDegree + m.choose 2 ≤ ∑ l, (g l).natDegree`. -/
theorem natDegree_hasseWronskian_add_choose_two_le_sum {R : Type*} [CommRing R] {m : ℕ}
    {g : Fin m → R[X]} (hg : hasseWronskian g ≠ 0) :
    (hasseWronskian g).natDegree + m.choose 2 ≤ ∑ l, (g l).natDegree := by
  have hterm_nz : ∀ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ • ∏ l : Fin m, hasseDeriv (σ l) (g l)) ≠ 0 →
      m.choose 2 ≤ ∑ l, (g l).natDegree ∧
      (Equiv.Perm.sign σ • ∏ l : Fin m, hasseDeriv (σ l) (g l)).natDegree + m.choose 2 ≤
        ∑ l, (g l).natDegree := by
    intro σ hσ
    have hprod_nz : ∏ l : Fin m, hasseDeriv (σ l) (g l) ≠ 0 := fun h0 ↦
      hσ (by simp [h0])
    have hfac_nz : ∀ l : Fin m, hasseDeriv (σ l) (g l) ≠ 0 := fun l hl ↦
      hprod_nz (Finset.prod_eq_zero (Finset.mem_univ l) hl)
    have hle_deg : ∀ l : Fin m, (σ l : ℕ) ≤ (g l).natDegree := by
      intro l
      by_contra hlt
      apply hfac_nz l
      ext n
      rw [hasseDeriv_coeff, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hsum_sig : ∑ l : Fin m, (σ l : ℕ) = m.choose 2 := by
      rw [Equiv.sum_comp σ (fun l : Fin m ↦ (l : ℕ)), Fin.sum_univ_eq_sum_range (fun x ↦ x) m,
        Finset.sum_range_id, Nat.choose_two_right]
    have hm_le : m.choose 2 ≤ ∑ l, (g l).natDegree := by
      rw [← hsum_sig]
      exact Finset.sum_le_sum fun l _ ↦ hle_deg l
    refine ⟨hm_le, ?_⟩
    have h1 : (Equiv.Perm.sign σ • ∏ l : Fin m, hasseDeriv (σ l) (g l)).natDegree ≤
        (∏ l : Fin m, hasseDeriv (σ l) (g l)).natDegree := by
      rw [Units.smul_def, zsmul_eq_mul]
      simpa using natDegree_mul_le (p := ((Equiv.Perm.sign σ : ℤ) : R[X]))
        (q := ∏ l : Fin m, hasseDeriv (σ l) (g l))
    have h2 : (∏ l : Fin m, hasseDeriv (σ l) (g l)).natDegree ≤
        ∑ l : Fin m, (hasseDeriv (σ l) (g l)).natDegree := natDegree_prod_le _ _
    have h3 : ∑ l : Fin m, (hasseDeriv (σ l) (g l)).natDegree ≤
        ∑ l : Fin m, ((g l).natDegree - (σ l : ℕ)) :=
      Finset.sum_le_sum fun l _ ↦ natDegree_hasseDeriv_le (g l) (σ l)
    have h4 : (∑ l : Fin m, ((g l).natDegree - (σ l : ℕ))) + m.choose 2 =
        ∑ l : Fin m, (g l).natDegree := by
      rw [← hsum_sig, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hle_deg l)
    omega
  have hne : ∃ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ • ∏ l : Fin m, hasseDeriv (σ l) (g l)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    rw [hasseWronskian_def, Matrix.det_apply]
    exact Finset.sum_eq_zero fun σ _ ↦ by simpa [Matrix.of_apply] using h σ
  obtain ⟨σ₀, hσ₀⟩ := hne
  have hm_le : m.choose 2 ≤ ∑ l, (g l).natDegree := (hterm_nz σ₀ hσ₀).1
  have hsum_deg : (hasseWronskian g).natDegree ≤ (∑ l, (g l).natDegree) - m.choose 2 := by
    rw [hasseWronskian_def, Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    by_cases hσ : (Equiv.Perm.sign σ • ∏ l : Fin m, hasseDeriv (σ l) (g l)) = 0
    · simp only [Matrix.of_apply]
      rw [hσ]
      simp
    · simpa only [Matrix.of_apply] using Nat.le_sub_of_add_le (hterm_nz σ hσ).2
  omega

private theorem hasseWronskian_update_add_finset {R : Type*} [CommRing R] {m : ℕ}
    (g : Fin m → R[X]) (j₀ : Fin m) (s : Finset (Fin m)) (hs : j₀ ∉ s) :
    hasseWronskian (Function.update g j₀ (g j₀ + ∑ j ∈ s, g j)) = hasseWronskian g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have hj₀s : j₀ ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
    have hj₀a : a ≠ j₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self a s)
    let g' := Function.update g j₀ (g j₀ + ∑ j ∈ s, g j)
    have ha_eq : g' a = g a := Function.update_of_ne hj₀a (g j₀ + ∑ j ∈ s, g j) g
    have hupd : Function.update g j₀ (g j₀ + ∑ j ∈ insert a s, g j) =
        Function.update g' j₀ (g' j₀ + (1 : R) • g' a) := by
      funext l
      rcases eq_or_ne l j₀ with rfl | hl
      · simp only [g', Function.update_self, ha_eq, one_smul, Finset.sum_insert has]
        ring
      · simp only [g', Function.update_of_ne hl]
    rw [hupd, hasseWronskian_update_add_smul g' hj₀a 1, ih hj₀s]

private theorem hasseWronskian_update_neg {R : Type*} [CommRing R] {m : ℕ}
    (g : Fin m → R[X]) (j₀ : Fin m) (f : R[X]) :
    hasseWronskian (Function.update g j₀ (-f)) = -hasseWronskian (Function.update g j₀ f) := by
  rw [hasseWronskian_def, hasseWronskian_def]
  let A : Matrix (Fin m) (Fin m) R[X] :=
    Matrix.of fun k l ↦ hasseDeriv k (Function.update g j₀ f l)
  let B : Matrix (Fin m) (Fin m) R[X] :=
    Matrix.of fun k l ↦ hasseDeriv k (Function.update g j₀ (-f) l)
  have hB : B = A.updateCol j₀ ((-1 : R[X]) • fun k ↦ A k j₀) := by
    ext k l
    rcases eq_or_ne l j₀ with rfl | hl
    · simp [A, B, Function.update_self, map_neg]
    · simp [A, B, hl]
  change B.det = -A.det
  rw [hB, Matrix.det_updateCol_smul]
  simp

private theorem associated_hasseWronskian_succAbove_zero {R : Type*} [CommRing R] {m : ℕ}
    {p : Fin (m + 1) → R[X]} (hsum : ∑ i, p i = 0) (r : Fin (m + 1)) :
    Associated (hasseWronskian (p ∘ r.succAbove))
      (hasseWronskian (p ∘ (0 : Fin (m + 1)).succAbove)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Associated.rfl
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq (x := r) (y := (0 : Fin (m + 1))) hr0
  set g : Fin m → R[X] := p ∘ (0 : Fin (m + 1)).succAbove
  have hg_sum : ∑ j : Fin m, g j = -p 0 := by
    have hsplit := Fin.sum_univ_succAbove p 0
    rw [hsum] at hsplit
    exact eq_neg_of_add_eq_zero_right (by simpa [g, add_comm] using hsplit.symm)
  have hsum_split : g j₀ + ∑ j ∈ Finset.univ.erase j₀, g j = -p 0 := by
    rw [Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₀), hg_sum]
  have hdet_sum : hasseWronskian g = hasseWronskian (Function.update g j₀ (-p 0)) := by
    rw [← hsum_split]
    exact (hasseWronskian_update_add_finset g j₀ (Finset.univ.erase j₀)
      (Finset.notMem_erase j₀ Finset.univ)).symm
  have hbij : ∃ σ : Equiv.Perm (Fin m), p ∘ r.succAbove = Function.update g j₀ (p 0) ∘ σ := by
    let f1 : Fin m → Fin (m + 1) := r.succAbove
    let f2 : Fin m → Fin (m + 1) := Function.update (0 : Fin (m + 1)).succAbove j₀ 0
    have hf1 : Function.Injective f1 := Fin.succAbove_right_injective
    have hf2 : Function.Injective f2 := by
      intro a b hab
      by_cases ha : a = j₀ <;> by_cases hb : b = j₀
      · exact ha.trans hb.symm
      · simp only [f2, ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab.symm (Fin.succAbove_ne 0 b)
      · simp only [f2, hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab (Fin.succAbove_ne 0 a)
      · simp only [f2, Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact Fin.succAbove_right_injective hab
    have hrng : Set.range f1 = Set.range f2 := by
      ext x
      simp only [Set.mem_range, f1, f2]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases hx0 : r.succAbove a = 0
        · exact ⟨j₀, by simp [hx0]⟩
        · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (x := r.succAbove a) (y := (0 : Fin (m + 1)))
            hx0
          have hbj : b ≠ j₀ := by
            rintro rfl
            rw [hj₀] at hb
            exact Fin.succAbove_ne r a hb.symm
          exact ⟨b, by rw [Function.update_of_ne hbj, hb]⟩
      · rintro ⟨a, rfl⟩
        by_cases ha : a = j₀
        · simp only [ha, Function.update_self]
          exact Fin.exists_succAbove_eq hr0.symm
        · rw [Function.update_of_ne ha]
          have hne_r : (0 : Fin (m + 1)).succAbove a ≠ r := by
            rw [← hj₀]
            exact fun h ↦ ha (Fin.succAbove_right_injective h)
          exact Fin.exists_succAbove_eq hne_r
    let eRng : Set.range f1 ≃ Set.range f2 :=
      Equiv.subtypeEquivRight fun x ↦ by rw [hrng]
    let σ : Equiv.Perm (Fin m) :=
      (Equiv.ofInjective f1 hf1).trans (eRng.trans (Equiv.ofInjective f2 hf2).symm)
    refine ⟨σ, ?_⟩
    funext a
    have hσ_eq : f2 (σ a) = f1 a :=
      congrArg Subtype.val ((Equiv.ofInjective f2 hf2).apply_symm_apply
        (eRng ((Equiv.ofInjective f1 hf1) a)))
    change p (f1 a) = Function.update g j₀ (p 0) (σ a)
    rw [← hσ_eq]
    rcases eq_or_ne (σ a) j₀ with h | h
    · simp [f2, h]
    · simp [f2, g, h]
  obtain ⟨σ, hσ⟩ := hbij
  rw [hσ, hasseWronskian_comp_perm, hdet_sum, hasseWronskian_update_neg]
  exact (associated_unit_mul_left _ _
    (Units.isUnit ((Units.map (Int.castRingHom R[X]).toMonoidHom)
      (Equiv.Perm.sign σ)))).trans Associated.rfl.neg_right

/-- For any zero-sum family `p : Fin (m + 1) → R[X]` over a commutative ring `R`, all minor
Hasse Wronskians `hasseWronskian (p ∘ r.succAbove)` are associated to one another. -/
theorem associated_hasseWronskian_succAbove_of_sum_eq_zero {R : Type*} [CommRing R] {m : ℕ}
    {p : Fin (m + 1) → R[X]} (hsum : ∑ i, p i = 0) (r s : Fin (m + 1)) :
    Associated (hasseWronskian (p ∘ r.succAbove)) (hasseWronskian (p ∘ s.succAbove)) :=
  (associated_hasseWronskian_succAbove_zero hsum r).trans
    (associated_hasseWronskian_succAbove_zero hsum s).symm

/-- If `p : Fin (m + 2) → K[X]` sums to zero and `hasseWronskian (p ∘ Fin.succ) ≠ 0`, then every
term `p i` is nonzero. -/
theorem ne_zero_of_sum_eq_zero_of_hasseWronskian_ne_zero {K : Type*} [Field K] {m : ℕ}
    {p : Fin (m + 2) → K[X]} (hsum : ∑ i, p i = 0)
    (hwronsk : hasseWronskian (p ∘ Fin.succ) ≠ 0) (i : Fin (m + 2)) : p i ≠ 0 := by
  intro hi
  have hassoc := associated_hasseWronskian_succAbove_of_sum_eq_zero hsum i 0
  have hzero_minor : hasseWronskian (p ∘ i.succAbove) = 0 := by
    apply hasseWronskian_eq_zero_of_not_linearIndependent
    intro hli
    have hsum_minor : ∑ j : Fin (m + 1), (p ∘ i.succAbove) j = 0 := by
      have hsplit := Fin.sum_univ_succAbove p i
      rw [hsum, hi, zero_add] at hsplit
      exact hsplit.symm
    have hcoeff : ∀ j : Fin (m + 1), (1 : K) = 0 := fun j ↦ by
      have h0 : ∑ j : Fin (m + 1), (1 : K) • (p ∘ i.succAbove) j = 0 := by
        simpa [one_smul] using hsum_minor
      exact linearIndependent_iff'.mp hli Finset.univ 1 h0 j (Finset.mem_univ j)
    exact one_ne_zero (hcoeff 0)
  rw [hzero_minor] at hassoc
  exact hwronsk (by simpa [Fin.succAbove_zero] using hassoc.eq_zero_iff.mp rfl)

/-- If `p : Fin (n + 1) → K[X]` sums to zero and its span has dimension `n` over a field `K`,
then omitting any index `r : Fin (n + 1)` leaves a `K`-linearly independent family. -/
theorem linearIndependent_succAbove_of_sum_eq_zero_of_finrank {K : Type*} [Field K] {n : ℕ}
    {p : Fin (n + 1) → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = n) (r : Fin (n + 1)) :
    LinearIndependent K (p ∘ r.succAbove) := by
  have hspan : Submodule.span K (Set.range (p ∘ r.succAbove)) =
      Submodule.span K (Set.range p) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨r.succAbove j, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hir : i = r
      · subst hir
        have hsplit := Fin.sum_univ_succAbove p i
        rw [hsum] at hsplit
        have hneg : p i = -∑ j : Fin n, (p ∘ i.succAbove) j :=
          eq_neg_of_add_eq_zero_left hsplit.symm
        rw [hneg]
        exact neg_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩)
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hir
        exact Submodule.subset_span ⟨j, by simp [hj]⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin n) = Module.finrank K (Submodule.span K (Set.range (p ∘ r.succAbove)))
  rw [hspan, hdim, Fintype.card_fin]

/-- If `p : Fin (m + 2) → K[X]` sums to zero and its span has dimension `m + 1` over a field `K`,
then every term `p i` is nonzero. -/
theorem ne_zero_of_sum_eq_zero_of_finrank {K : Type*} [Field K] {m : ℕ}
    {p : Fin (m + 2) → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = m + 1)
    (i : Fin (m + 2)) : p i ≠ 0 := by
  intro hi
  have hli := linearIndependent_succAbove_of_sum_eq_zero_of_finrank hsum hdim i
  have hsum_minor : ∑ j : Fin (m + 1), (p ∘ i.succAbove) j = 0 := by
    have hsplit := Fin.sum_univ_succAbove p i
    rw [hsum, hi, zero_add] at hsplit
    exact hsplit.symm
  have hcoeff : ∀ j : Fin (m + 1), (1 : K) = 0 := fun j ↦
    linearIndependent_iff'.mp hli Finset.univ 1 (by simpa [one_smul] using hsum_minor) j
      (Finset.mem_univ j)
  exact one_ne_zero (hcoeff 0)

end HasseWronskianDivisibility

section RadicalAndGcdExtraction

open scoped Polynomial

/-- The degree of the squarefree radical `radical f` in `K[X]` over a field `K` is independent of
the choice of `NormalizationMonoid K[X]` instance. -/
theorem natDegree_radical_congr {K : Type*} [Field K]
    (inst₁ inst₂ : NormalizationMonoid K[X]) (f : K[X]) :
    (@radical K[X] _ inst₁ _ f).natDegree = (@radical K[X] _ inst₂ _ f).natDegree := by
  classical
  by_cases hf : f = 0
  · subst hf
    simp [radical_zero]
  have hsub : ∀ i₁ i₂ : NormalizationMonoid K[X],
      @radical K[X] _ i₁ _ f ∣ @radical K[X] _ i₂ _ f := by
    intro i₁ i₂
    have hdvd_elem : ∀ q, Irreducible q → q ∣ f → q ∣ @radical K[X] _ i₂ _ f := fun q hq hqf ↦
      let _ := i₂
      (dvd_radical_iff_of_irreducible hq hf).mpr hqf
    have hne₂ : @radical K[X] _ i₂ _ f ≠ 0 :=
      let _ := i₂
      radical_ne_zero
    let _ := i₁
    rw [dvd_iff_normalizedFactors_le_normalizedFactors radical_ne_zero hne₂,
      Multiset.le_iff_count]
    intro q
    by_cases hq : q ∈ normalizedFactors (radical f)
    · have hnodup : (normalizedFactors (radical f)).Nodup :=
        (squarefree_iff_nodup_normalizedFactors radical_ne_zero).mp squarefree_radical
      have hcnt1 : (normalizedFactors (radical f)).count q = 1 :=
        Multiset.count_eq_one_of_mem hnodup hq
      have hq_irr : Irreducible q := irreducible_of_normalized_factor q hq
      have hqdvd2 : q ∣ @radical K[X] _ i₂ _ f :=
        hdvd_elem q hq_irr ((dvd_of_mem_normalizedFactors hq).trans radical_dvd_self)
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hq_irr.ne_zero hne₂).mp hqdvd2
      have hmem2 : normalize q ∈ normalizedFactors (@radical K[X] _ i₂ _ f) := by
        rw [normalizedFactors_irreducible hq_irr] at hle
        exact Multiset.mem_of_le hle (by simp)
      rw [normalize_normalized_factor q hq] at hmem2
      have hpos : 1 ≤ (normalizedFactors (@radical K[X] _ i₂ _ f)).count q :=
        Multiset.one_le_count_iff_mem.mpr hmem2
      omega
    · rw [Multiset.count_eq_zero_of_notMem hq]
      exact Nat.zero_le _
  exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (associated_of_dvd_dvd (hsub inst₁ inst₂) (hsub inst₂ inst₁)))

/-- Greatest common divisor extraction over a field `K`: any family `p : ι → K[X]` with at
least one nonzero member factors as `p i = g * q i` with `g ≠ 0` and
`Ideal.span (Set.range q) = ⊤`. -/
theorem exists_mul_ideal_span_eq_top {K : Type*} [Field K] {ι : Type*}
    (p : ι → K[X]) (hne : ∃ i, p i ≠ 0) :
    ∃ (g : K[X]) (q : ι → K[X]), g ≠ 0 ∧ (∀ i, p i = g * q i) ∧
      Ideal.span (Set.range q) = ⊤ := by
  classical
  set I := Ideal.span (Set.range p)
  let g : K[X] := Submodule.IsPrincipal.generator I
  have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
  have hdvd : ∀ i, g ∣ p i := fun i ↦ by
    have hi : p i ∈ Ideal.span {g} := by
      rw [Ideal.span_singleton_generator I]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mp hi
  have hg0 : g ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro h0
    obtain ⟨c, hc⟩ := hdvd i
    exact hi (by rw [hc, h0, zero_mul])
  choose q hq using hdvd
  refine ⟨g, q, hg0, hq, ?_⟩
  rw [Ideal.eq_top_iff_one]
  change (1 : K[X]) ∈ Submodule.span K[X] (Set.range q)
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  change g ∈ Submodule.span K[X] (Set.range p) at hg_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg_mem
  obtain ⟨c, hc⟩ := hg_mem
  refine ⟨c, mul_left_cancel₀ hg0 ?_⟩
  calc g * c.sum (fun i a ↦ a • q i)
      = ∑ i ∈ c.support, c i * (g * q i) := by
        rw [Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul]; ring
    _ = c.sum (fun i a ↦ a • p i) := by
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, ← hq i]
    _ = g := hc
    _ = g * 1 := (mul_one g).symm

/-- Over a field `K`, a family `p : ι → K[X]` generates the unit ideal
`Ideal.span (Set.range p) = ⊤` if and only if every common divisor of all `p i` is a
unit in `K[X]`. -/
theorem ideal_span_range_eq_top_iff_forall_isUnit_of_dvd {K : Type*} [Field K]
    {ι : Type*} (p : ι → K[X]) :
    Ideal.span (Set.range p) = ⊤ ↔ ∀ d : K[X], (∀ i, d ∣ p i) → IsUnit d := by
  classical
  constructor
  · intro htop d hdvd
    have hsub : Ideal.span (Set.range p) ≤ Ideal.span {d} := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdvd i)
    rw [htop, top_le_iff] at hsub
    exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (hsub ▸ Submodule.mem_top))
  · intro hunit
    set I := Ideal.span (Set.range p)
    let g : K[X] := Submodule.IsPrincipal.generator I
    have hgen : I = Ideal.span {g} := (Ideal.span_singleton_generator I).symm
    have hdvd : ∀ i, g ∣ p i := fun i ↦
      Ideal.mem_span_singleton.mp (hgen ▸ Ideal.subset_span ⟨i, rfl⟩)
    exact hgen.trans (Ideal.span_singleton_eq_top.mpr (hunit g hdvd))

end RadicalAndGcdExtraction

end Polynomial
