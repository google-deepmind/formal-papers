module

public import PaperLib.NumberTheory.Cyclotomic.PrimePowerNorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.Combinatorics.Configuration.ProjectiveArcExtension
import PaperLib.Combinatorics.MenonDifferenceSet.ExcludedFamilies
import PaperLib.Combinatorics.MenonDifferenceSet.ParabolaObstruction
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine Line-Family Obstructions for Cyclic-Sylow-$2$ Menon Quotients

This module proves the four branch obstructions for the coupled Fourier-autocorrelation system
$(B, D', A, C)$ on $(\mathbb{Z}/p\mathbb{Z})^2$ ($p \ge 5$ prime) arising from Menon difference
sets in groups of order $4p^2$ with elementary abelian Sylow $p$-subgroup and cyclic Sylow
$2$-subgroup:

1. **Affine line projection and cyclotomic helpers**: additivity, negation, line cardinality, and
   projection-grouped character sums for `PaperLib.Cyclotomic.projDir`.
2. **Single-direction / quadratic $p$-line branch (`false_of_single_dir_quad_lines`)**: ruled out
   via the projective-arc quadratic envelope, mod-$4$ autocorrelation rigidity, and one-dimensional
   cyclotomic Fourier inversion.
3. **Constant-support branch (`false_of_constant_support`)**: ruled out by parity divisibility in
   $\mathbb{Z}[\zeta_p]$.
4. **Concurrent-pencils branch (`false_of_concurrent_pencils`)**: ruled out by a mod-$2$
   shift-autocorrelation count parallel to a line of the $B$-pencil.
5. **Parabolic $(p - 1)$-line branch (`false_of_parabolic_line_family`)**: reduced by an affine
   change of coordinates to `Finset.not_exists_caseB_parabola_autocorr`.

All proofs use standard Lean axioms.

## Main declarations

- `Finset.CyclicFourObstruction.projDir_add`, `Finset.CyclicFourObstruction.projDir_neg`,
  `Finset.CyclicFourObstruction.projDir_zero`, `Finset.CyclicFourObstruction.card_projDir_eq`
- `Finset.CyclicFourObstruction.normSq_zmod_prime_to_sign`,
  `Finset.CyclicFourObstruction.zmod_prime_charSum_eq_proj`
- `Finset.CyclicFourObstruction.false_of_single_dir_quad_lines`
- `Finset.CyclicFourObstruction.false_of_constant_support`
- `Finset.CyclicFourObstruction.false_of_concurrent_pencils`
- `Finset.CyclicFourObstruction.false_of_parabolic_line_family`

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset.CyclicFourObstruction

open Finset PaperLib.Cyclotomic MenonQuotient

/-! ### Section 1: Affine Line Geometry and Cyclotomic Helpers -/

section AffineHelpers

/-- Additivity of the affine direction projection `PaperLib.Cyclotomic.projDir`. -/
theorem projDir_add {p : ℕ} (d : Option (ZMod p)) (u v : ZMod p × ZMod p) :
    projDir d (u + v) = projDir d u + projDir d v := by
  cases d with
  | none => rfl
  | some m => simp only [projDir_some, Prod.fst_add, Prod.snd_add]; ring

private lemma projDir_sub {p : ℕ} (d : Option (ZMod p)) (u v : ZMod p × ZMod p) :
    projDir d (u - v) = projDir d u - projDir d v := by
  cases d with
  | none => rfl
  | some m => simp only [projDir_some, Prod.fst_sub, Prod.snd_sub]; ring

/-- Negation equivariance of the affine direction projection `PaperLib.Cyclotomic.projDir`. -/
theorem projDir_neg {p : ℕ} (d : Option (ZMod p)) (u : ZMod p × ZMod p) :
    projDir d (-u) = -projDir d u := by
  cases d with
  | none => rfl
  | some m => simp only [projDir_some, Prod.fst_neg, Prod.snd_neg]; ring

/-- The affine direction projection `PaperLib.Cyclotomic.projDir` sends `0` to `0`. -/
theorem projDir_zero {p : ℕ} (d : Option (ZMod p)) : projDir d (0 : ZMod p × ZMod p) = 0 := by
  cases d with
  | none => rfl
  | some m => simp only [projDir_some, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self]

private lemma projDir_smul {p : ℕ} (d : Option (ZMod p)) (r : ZMod p) (u : ZMod p × ZMod p) :
    projDir d (r * u.1, r * u.2) = r * projDir d u := by
  cases d with | none => rfl | some m => simp only [projDir_some]; ring

private lemma projDir_eq_zero_imp_eq {p : ℕ} (hp : p.Prime) {d₁ d₂ : Option (ZMod p)}
    {v : ZMod p × ZMod p} (hv : v ≠ 0) (h1 : projDir d₁ v = 0) (h2 : projDir d₂ v = 0) :
    d₁ = d₂ := by
  have : Fact p.Prime := ⟨hp⟩
  cases d₁ with
  | none =>
    cases d₂ with
    | none => rfl
    | some m =>
      simp only [projDir_none] at h1; simp only [projDir_some, h1, mul_zero, sub_zero] at h2
      exact absurd (Prod.ext h1 h2) hv
  | some m₁ =>
    cases d₂ with
    | none =>
      simp only [projDir_none] at h2; simp only [projDir_some, h2, mul_zero, sub_zero] at h1
      exact absurd (Prod.ext h2 h1) hv
    | some m₂ =>
      simp only [projDir_some] at h1 h2
      rcases mul_eq_zero.mp (show (m₁ - m₂) * v.1 = 0 by linear_combination h2 - h1) with hm | hv1
      · exact congrArg some (sub_eq_zero.mp hm)
      · exact absurd (Prod.ext hv1 (show v.2 = 0 by linear_combination h1 + m₁ * hv1)) hv

private noncomputable def dirPairEquiv {p : ℕ} [NeZero p] (hp : p.Prime)
    {d₁ d₂ : Option (ZMod p)} (hne : d₁ ≠ d₂) : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) :=
  let f : (ZMod p × ZMod p) →+ (ZMod p × ZMod p) :=
    { toFun := fun v ↦ (projDir d₁ v, projDir d₂ v)
      map_zero' := Prod.ext (projDir_zero d₁) (projDir_zero d₂)
      map_add' := fun u v ↦ Prod.ext (projDir_add d₁ u v) (projDir_add d₂ u v) }
  AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun u v huv ↦ by
      have h0 : f (u - v) = 0 := by rw [map_sub, huv, sub_self]
      by_contra hne_uv
      exact hne (projDir_eq_zero_imp_eq hp (sub_ne_zero.mpr hne_uv)
        (congrArg Prod.fst h0) (congrArg Prod.snd h0)), rfl⟩)

/-- Every affine line `projDir d v = a` in `(ZMod p) × (ZMod p)` has cardinality `p`. -/
theorem card_projDir_eq {p : ℕ} [NeZero p] (d : Option (ZMod p)) (a : ZMod p) :
    #((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ projDir d v = a) = p := by
  cases d with
  | none =>
    refine (Finset.card_bij (fun v _ ↦ v.2) (fun _ _ ↦ mem_univ _)
      (fun u hu v hv heq ↦ Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) heq)
      (fun y _ ↦ ⟨(a, y), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans
      (by rw [card_univ, ZMod.card])
  | some m =>
    refine (Finset.card_bij (fun v _ ↦ v.1) (fun _ _ ↦ mem_univ _)
      (fun u hu v hv heq ↦ Prod.ext heq (by
        have h1 : u.2 - m * u.1 = a := (mem_filter.mp hu).2
        have h2 : v.2 - m * v.1 = a := (mem_filter.mp hv).2
        linear_combination h1 - h2 + m * heq))
      (fun x _ ↦ ⟨(x, m * x + a), mem_filter.mpr ⟨mem_univ _, by simp only [projDir_some]; ring⟩,
        rfl⟩)).trans (by rw [card_univ, ZMod.card])

private lemma card_inter_lines {p : ℕ} [NeZero p] (hp : p.Prime)
    {d₁ d₂ : Option (ZMod p)} (hne : d₁ ≠ d₂) (c₁ c₂ : ZMod p) :
    #((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ projDir d₁ v = c₁ ∧ projDir d₂ v = c₂) =
      1 := by
  let e := dirPairEquiv hp hne
  rw [show (univ : Finset (ZMod p × ZMod p)).filter
      (fun v ↦ projDir d₁ v = c₁ ∧ projDir d₂ v = c₂) = {e.symm (c₁, c₂)} by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton, e.eq_symm_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩,
    card_singleton]

private lemma exists_ker_projDir {p : ℕ} (hp : p.Prime) (d : Option (ZMod p)) :
    ∃ g : ZMod p × ZMod p, g ≠ 0 ∧ projDir d g = 0 ∧
      ∀ d' : Option (ZMod p), d' ≠ d → projDir d' g ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  cases d with
  | none =>
    refine ⟨(0, 1), fun h ↦ one_ne_zero (congrArg Prod.snd h), rfl, fun d' hd' ↦ ?_⟩
    cases d' with
    | none => exact absurd rfl hd'
    | some m => simp only [projDir_some, mul_zero, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  | some m =>
    refine ⟨(1, m), fun h ↦ one_ne_zero (congrArg Prod.fst h),
      by simp only [projDir_some, mul_one, sub_self], fun d' hd' ↦ ?_⟩
    cases d' with
    | none => simp only [projDir_none, ne_eq, one_ne_zero, not_false_eq_true]
    | some m' =>
      simp only [projDir_some, mul_one]; exact sub_ne_zero.mpr fun h ↦ hd' (congrArg some h.symm)

private lemma autocorr_affine_equiv {p : ℕ} [NeZero p]
    (L : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (v₀ : ZMod p × ZMod p)
    (A C : ZMod p × ZMod p → ℤ)
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0) :
    ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A (L v + v₀) * A (L (v - g) + v₀)) +
        (∑ v : ZMod p × ZMod p, C (L v + v₀) * C (L (v - g) + v₀)) =
      if g = 0 then (p : ℤ) ^ 2 else 0 := fun g ↦ by
  let Φ : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) := L.toEquiv.trans (Equiv.addRight v₀)
  have hsum : ∀ f : ZMod p × ZMod p → ℤ,
      ∑ v : ZMod p × ZMod p, f (L v + v₀) * f (L (v - g) + v₀) =
        ∑ u : ZMod p × ZMod p, f u * f (u - L g) := fun f ↦
    Fintype.sum_equiv Φ _ _ fun v ↦ by
      change f (L v + v₀) * f (L (v - g) + v₀) = f (L v + v₀) * f (L v + v₀ - L g)
      rw [map_sub]; congr 2; abel
  rw [hsum A, hsum C, hauto (L g)]; simp only [map_eq_zero_iff L L.injective]

/-- An integer function on `ZMod p` whose primitive `p`-th character sums all have
squared modulus `p ^ 2` evaluates to `ε * p * ζ ^ j` for a sign `ε ∈ {1, -1}` and shift
`j : ZMod p`. -/
theorem normSq_zmod_prime_to_sign {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : Odd p)
    (f : ZMod p → ℤ)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → ‖∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2) :
    ∃ (ε : ℤ) (j : ZMod p), (ε = 1 ∨ ε = -1) ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := hp_odd
  have aux : ∀ {m : ℕ} [NeZero m] (_ : p ^ 1 = m) (g : ZMod m → ℤ),
      (∀ ζ : ℂ, IsPrimitiveRoot ζ m → ‖∑ x : ZMod m, (g x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2) →
      ∃ (ε : ℤ) (j : ZMod m), (ε = 1 ∨ ε = -1) ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ m →
        ∑ x : ZMod m, (g x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val := by
    rintro _ _ rfl; exact exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq Nat.one_pos
  exact aux (pow_one p) f hf

/-- Grouping a two-dimensional character sum on `(ZMod p) × (ZMod p)` along fibers of
`PaperLib.Cyclotomic.projDir d` yields the one-dimensional character sum of its line
projections. -/
theorem zmod_prime_charSum_eq_proj {p : ℕ} [NeZero p] (d : Option (ZMod p))
    (F : ZMod p × ZMod p → ℤ) (ζ : ℂ) :
    ∑ x : ZMod p, ((∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter fun v ↦ projDir d v = x,
        F v : ℤ) : ℂ) * ζ ^ x.val =
      ∑ v : ZMod p × ZMod p, (F v : ℂ) * ζ ^ (projDir d v).val := by
  have hrew : ∀ x : ZMod p,
      ((∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter fun v ↦ projDir d v = x, F v : ℤ) : ℂ) *
          ζ ^ x.val =
        ∑ v : ZMod p × ZMod p, if projDir d v = x then (F v : ℂ) * ζ ^ x.val else 0 := fun x ↦ by
    rw [Int.cast_sum, sum_filter, sum_mul]; simp_rw [ite_mul, zero_mul]
  simp_rw [hrew]; rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_eq_single (projDir d v) (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
    (fun h ↦ absurd (mem_univ _) h)]
  simp only [ite_true]

end AffineHelpers

/-! ### Section 2: Case 1 — Single-Direction $B$ and Quadratic $p$-Line Family for $D'$ -/

section Case1

private lemma card_quad_line_eq_one_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (A₀ : (ZMod p)ˣ) (x₀ y₀ : ZMod p) (b : ZMod p → ZMod p)
    (hb : ∀ m : ZMod p, b m = y₀ - m * x₀ - (A₀ : ZMod p) * m ^ 2) (pt : ZMod p × ZMod p) :
    #((univ : Finset (ZMod p)).filter fun m : ZMod p ↦ pt.2 = m * pt.1 + b m) = 1 ↔
      pt.2 = y₀ + (4 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := CaseBParabola.two_ne_zero_zmod hp5
  have h2A : (2 : ZMod p) * (A₀ : ZMod p) ≠ 0 := mul_ne_zero h2 A₀.ne_zero
  have h4A : (4 : ZMod p) * (A₀ : ZMod p) ≠ 0 :=
    mul_ne_zero (CaseBParabola.four_ne_zero_zmod hp hp5) A₀.ne_zero
  let Δ : ZMod p := (pt.1 - x₀) ^ 2 - 4 * (A₀ : ZMod p) * (pt.2 - y₀)
  have hiff : ∀ m : ZMod p,
      (pt.2 = m * pt.1 + b m) ↔ (2 * (A₀ : ZMod p) * m - (pt.1 - x₀)) ^ 2 = Δ := fun m ↦ by
    rw [hb m]; dsimp only [Δ]
    exact ⟨fun hm ↦ by linear_combination (4 * (A₀ : ZMod p)) * hm, fun hm ↦
      sub_eq_zero.mp ((mul_eq_zero.mp (show 4 * (A₀ : ZMod p) *
        (pt.2 - (m * pt.1 + (y₀ - m * x₀ - (A₀ : ZMod p) * m ^ 2))) = 0 by
          linear_combination hm)).resolve_left h4A)⟩
  have hΔ0 : Δ = 0 ↔ pt.2 = y₀ + (4 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀) ^ 2 := by
    dsimp only [Δ]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : 4 * (A₀ : ZMod p) * (pt.2 - y₀) = (pt.1 - x₀) ^ 2 := by linear_combination -h
      have h2' : pt.2 - y₀ = (4 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀) ^ 2 := by
        rw [← h1, ← mul_assoc, inv_mul_cancel₀ h4A, one_mul]
      linear_combination h2'
    · have h1 : pt.2 - y₀ = (4 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀) ^ 2 := by linear_combination h
      rw [h1, ← mul_assoc, mul_inv_cancel₀ h4A, one_mul, sub_self]
  rw [← hΔ0, show ((univ : Finset (ZMod p)).filter fun m ↦ pt.2 = m * pt.1 + b m) =
      (univ : Finset (ZMod p)).filter fun m ↦ (2 * (A₀ : ZMod p) * m - (pt.1 - x₀)) ^ 2 = Δ by
    ext m; simp only [mem_filter, mem_univ, true_and, hiff]]
  by_cases hΔ : Δ = 0
  · simp only [hΔ, iff_true]
    rw [show ((univ : Finset (ZMod p)).filter fun m ↦
        (2 * (A₀ : ZMod p) * m - (pt.1 - x₀)) ^ 2 = 0) =
        {(2 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀)} by
      ext m; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hm ↦ by
        have hlin : 2 * (A₀ : ZMod p) * m = pt.1 - x₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hm)
        rw [← hlin, ← mul_assoc, inv_mul_cancel₀ h2A, one_mul],
        fun hm ↦ by rw [hm, ← mul_assoc, mul_inv_cancel₀ h2A, one_mul, sub_self,
          zero_pow two_ne_zero]⟩, card_singleton]
  · simp only [hΔ, iff_false]
    by_cases hsq : IsSquare Δ
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h0 ↦ hΔ (by rw [hr, h0, mul_zero])
      have hr_ne : r ≠ -r := fun h ↦
        h2 ((mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination h)).resolve_right hr0)
      let m₁ : ZMod p := (2 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀ + r)
      let m₂ : ZMod p := (2 * (A₀ : ZMod p))⁻¹ * (pt.1 - x₀ - r)
      have hm12 : m₁ ≠ m₂ := fun h ↦ hr_ne (by
        have hmul := congrArg (fun z ↦ 2 * (A₀ : ZMod p) * z) h
        dsimp only [m₁, m₂] at hmul
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2A, one_mul, one_mul] at hmul
        linear_combination hmul)
      rw [show ((univ : Finset (ZMod p)).filter fun m ↦
          (2 * (A₀ : ZMod p) * m - (pt.1 - x₀)) ^ 2 = Δ) = {m₁, m₂} by
        ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        refine ⟨fun h ↦ h.imp (fun h1 ↦ by
            have h' : 2 * (A₀ : ZMod p) * m = pt.1 - x₀ + r := by linear_combination h1
            dsimp only [m₁]; rw [← h', ← mul_assoc, inv_mul_cancel₀ h2A, one_mul])
          (fun h1 ↦ by
            have h' : 2 * (A₀ : ZMod p) * m = pt.1 - x₀ - r := by linear_combination h1
            dsimp only [m₂]; rw [← h', ← mul_assoc, inv_mul_cancel₀ h2A, one_mul]), ?_⟩
        rintro (rfl | rfl)
        · left; dsimp only [m₁]; rw [← mul_assoc, mul_inv_cancel₀ h2A, one_mul]; ring
        · right; dsimp only [m₂]; rw [← mul_assoc, mul_inv_cancel₀ h2A, one_mul]; ring,
        card_pair hm12]; omega
    · rw [show ((univ : Finset (ZMod p)).filter fun m ↦
          (2 * (A₀ : ZMod p) * m - (pt.1 - x₀)) ^ 2 = Δ) = ∅ by
        ext m; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hm ↦ hsq ⟨2 * (A₀ : ZMod p) * m - (pt.1 - x₀), by rw [← sq, hm]⟩, card_empty]
      omega

private lemma false_of_case1_normalized {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (b : ZMod p → ZMod p)
    (hno3 : ∀ pt : ZMod p × ZMod p,
      #((univ : Finset (ZMod p)).filter fun m : ZMod p ↦ pt.2 = m * pt.1 + b m) ≤ 2)
    (A C : ZMod p × ZMod p → ℤ)
    (hA_supp : ∀ pt : ZMod p × ZMod p, (pt.1 ≠ 0 → A pt = 1 ∨ A pt = -1) ∧ (pt.1 = 0 → A pt = 0))
    (hC_supp : ∀ pt : ZMod p × ZMod p,
      (#((univ : Finset (ZMod p)).filter fun m : ZMod p ↦ pt.2 = m * pt.1 + b m) = 1 →
        C pt = 1 ∨ C pt = -1) ∧
      (#((univ : Finset (ZMod p)).filter fun m : ZMod p ↦ pt.2 = m * pt.1 + b m) ≠ 1 → C pt = 0))
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ pt : ZMod p × ZMod p, A pt * A (pt - g)) + (∑ pt : ZMod p × ZMod p, C pt * C (pt - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := CaseBParabola.two_ne_zero_zmod hp5
  have h4 : (4 : ZMod p) ≠ 0 := CaseBParabola.four_ne_zero_zmod hp hp5
  obtain ⟨A₀, x₀, y₀, hb⟩ :=
    Configuration.exists_quadratic_of_no_three_concurrent_lines_all hp hp5 b hno3
  have h4A : (4 : ZMod p) * (A₀ : ZMod p) ≠ 0 := mul_ne_zero h4 A₀.ne_zero
  let f : ZMod p → ZMod p := fun x ↦ y₀ + (4 * (A₀ : ZMod p))⁻¹ * (x - x₀) ^ 2
  let c₀ : ZMod p → ℤ := fun x ↦ C (x, f x)
  have hc₀_pm : ∀ x : ZMod p, c₀ x = 1 ∨ c₀ x = -1 := fun x ↦
    (hC_supp (x, f x)).1 ((card_quad_line_eq_one_iff hp hp5 A₀ x₀ y₀ b hb (x, f x)).mpr rfl)
  have hC_eq : ∀ x y : ZMod p, C (x, y) = if y = f x then c₀ x else 0 := fun x y ↦ by
    by_cases hy : y = f x
    · subst hy; simp only [ite_true, c₀]
    · simp only [hy, ite_false]
      exact (hC_supp (x, y)).2 fun h1 ↦
        hy ((card_quad_line_eq_one_iff hp hp5 A₀ x₀ y₀ b hb (x, y)).mp h1)
  have hC_auto_zero : ∀ g₂ : ZMod p, g₂ ≠ 0 →
      ∑ pt : ZMod p × ZMod p, C pt * C (pt - (0, g₂)) = 0 := fun g₂ hg₂ ↦
    sum_eq_zero fun ⟨x, y⟩ _ ↦ by
      change C (x, y) * C (x - 0, y - g₂) = 0; rw [sub_zero, hC_eq x y, hC_eq x (y - g₂)]
      split_ifs with h1 h2'
      · exact absurd (by linear_combination h1 - h2') hg₂
      · simp
      · simp
      · simp
  let xSol : ZMod p → ZMod p → ZMod p :=
    fun g₁ g₂ ↦ x₀ + 2 * (A₀ : ZMod p) * g₁⁻¹ * g₂ + (2 : ZMod p)⁻¹ * g₁
  have hf_diff_iff : ∀ {g₁ : ZMod p}, g₁ ≠ 0 → ∀ x g₂ : ZMod p,
      f x - g₂ = f (x - g₁) ↔ x = xSol g₁ g₂ := fun {g₁} hg₁ x g₂ ↦ by
    dsimp only [f, xSol]
    refine ⟨fun h ↦ ?_, fun hx ↦ by subst hx; field_simp [h2, h4, A₀.ne_zero, hg₁]; ring⟩
    have h1 : (4 * (A₀ : ZMod p))⁻¹ * ((x - x₀) ^ 2 - (x - g₁ - x₀) ^ 2) = g₂ := by
      linear_combination h
    have h2' : (x - x₀) ^ 2 - (x - g₁ - x₀) ^ 2 = 4 * (A₀ : ZMod p) * g₂ := by
      have := congrArg (fun z ↦ 4 * (A₀ : ZMod p) * z) h1
      rwa [← mul_assoc, mul_inv_cancel₀ h4A, one_mul] at this
    have h3 : 2 * g₁ * (x - x₀) = 4 * (A₀ : ZMod p) * g₂ + g₁ ^ 2 := by linear_combination h2'
    have h4' : x - x₀ = (2 * g₁)⁻¹ * (4 * (A₀ : ZMod p) * g₂ + g₁ ^ 2) := by
      rw [← h3, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero h2 hg₁), one_mul]
    have h5 : (2 * g₁)⁻¹ * (4 * (A₀ : ZMod p) * g₂ + g₁ ^ 2) =
        2 * (A₀ : ZMod p) * g₁⁻¹ * g₂ + (2 : ZMod p)⁻¹ * g₁ := by field_simp [h2, hg₁]; ring
    linear_combination h4' + h5
  have hC_auto_ne : ∀ {g₁ : ZMod p}, g₁ ≠ 0 → ∀ g₂ : ZMod p,
      ∑ pt : ZMod p × ZMod p, C pt * C (pt - (g₁, g₂)) =
        c₀ (xSol g₁ g₂) * c₀ (xSol g₁ g₂ - g₁) := fun {g₁} hg₁ g₂ ↦ by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod p, ∑ y : ZMod p, C (x, y) * C ((x, y) - (g₁, g₂)) =
        if x = xSol g₁ g₂ then c₀ x * c₀ (x - g₁) else 0 := fun x ↦ by
      rw [sum_eq_single (f x) (fun y _ hy ↦ by
        rw [hC_eq x y, ite_eq_right_iff.mpr fun h ↦ absurd h hy, zero_mul])
        (fun h ↦ absurd (mem_univ _) h)]
      change C (x, f x) * C (x - g₁, f x - g₂) = _
      rw [hC_eq x (f x), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hC_eq (x - g₁) (f x - g₂)]
      by_cases hx : x = xSol g₁ g₂
      · simp only [hx, ite_true, (hf_diff_iff hg₁ (xSol g₁ g₂) g₂).mpr rfl]
      · have hne : f x - g₂ ≠ f (x - g₁) := fun h ↦ hx ((hf_diff_iff hg₁ x g₂).mp h)
        simp only [hx, hne, ite_false, mul_zero]
    simp_rw [hinner]
    rw [sum_eq_single (xSol g₁ g₂) (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
      (fun h ↦ absurd (mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  let u : ZMod p × ZMod p → ℤ := fun pt ↦ if A pt = 1 then 0 else 1
  have hA_u : ∀ x y : ZMod p, x ≠ 0 → A (x, y) = 1 - 2 * u (x, y) := fun x y hx ↦ by
    dsimp only [u]; rcases (hA_supp (x, y)).1 hx with h1 | h1 <;> simp [h1]
  have hA_mod4 : ∀ {g₁ : ZMod p}, g₁ ≠ 0 → ∀ g₂ g₂' : ZMod p,
      (4 : ℤ) ∣ (∑ pt : ZMod p × ZMod p, A pt * A (pt - (g₁, g₂))) -
        (∑ pt : ZMod p × ZMod p, A pt * A (pt - (g₁, g₂'))) := fun {g₁} hg₁ g₂ g₂' ↦ by
    let U : ZMod p → ℤ := fun x ↦ ∑ y : ZMod p, u (x, y)
    let M : ZMod p → ℤ := fun x ↦ if x = 0 ∨ x = g₁ then 0 else (p : ℤ) - 2 * U x - 2 * U (x - g₁)
    have hcong : ∀ t : ZMod p,
        (4 : ℤ) ∣ (∑ pt : ZMod p × ZMod p, A pt * A (pt - (g₁, t))) - ∑ x : ZMod p, M x := by
      intro t; rw [Fintype.sum_prod_type, ← sum_sub_distrib]
      refine Finset.dvd_sum fun x _ ↦ ?_
      by_cases hx : x = 0 ∨ x = g₁
      · rw [show M x = 0 by simp [M, hx], sub_zero, sum_eq_zero fun y _ ↦ by
          change A (x, y) * A (x - g₁, y - t) = 0
          rcases hx with rfl | rfl
          · rw [(hA_supp (0, y)).2 rfl, zero_mul]
          · rw [sub_self, (hA_supp (0, y - t)).2 rfl, mul_zero]]; exact dvd_zero 4
      · push Not at hx
        have hxg : x - g₁ ≠ 0 := sub_ne_zero.mpr hx.2
        have hUshift : ∑ y : ZMod p, u (x - g₁, y - t) = U (x - g₁) :=
          Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ ↦ rfl
        have hrow : ∑ y : ZMod p, A (x, y) * A ((x, y) - (g₁, t)) =
            ((p : ℤ) - 2 * U x - 2 * U (x - g₁)) +
              4 * ∑ y : ZMod p, u (x, y) * u (x - g₁, y - t) := by
          have hpt : ∀ y : ZMod p, A (x, y) * A ((x, y) - (g₁, t)) =
              1 - 2 * u (x, y) - 2 * u (x - g₁, y - t) + 4 * (u (x, y) * u (x - g₁, y - t)) := by
            intro y; change A (x, y) * A (x - g₁, y - t) = _
            rw [hA_u x y hx.1, hA_u _ _ hxg]; ring
          simp_rw [hpt]
          rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
            ZMod.card, nsmul_eq_mul, mul_one, ← mul_sum, ← mul_sum, ← mul_sum, hUshift]
        rw [hrow, show M x = (p : ℤ) - 2 * U x - 2 * U (x - g₁) by simp [M, hx.1, hx.2],
          add_sub_cancel_left]; exact dvd_mul_right 4 _
    have hsub := dvd_sub (hcong g₂) (hcong g₂'); rwa [sub_sub_sub_cancel_right] at hsub
  have hA_eq_neg_C : ∀ {g₁ : ZMod p}, g₁ ≠ 0 → ∀ g₂ : ZMod p,
      ∑ pt : ZMod p × ZMod p, A pt * A (pt - (g₁, g₂)) =
        -(c₀ (xSol g₁ g₂) * c₀ (xSol g₁ g₂ - g₁)) := fun {g₁} hg₁ g₂ ↦ by
    have h := hauto (g₁, g₂)
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (congrArg Prod.fst h0) hg₁, hC_auto_ne hg₁ g₂] at h
    linarith
  have hc₀_step_const : ∀ x : ZMod p, c₀ x * c₀ (x - 1) = c₀ 0 * c₀ (-1) := fun x ↦ by
    have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
    let g₂ : ZMod p := f x - f (x - 1); let g₂' : ZMod p := f 0 - f (-1)
    have hx : xSol 1 g₂ = x := ((hf_diff_iff h1 x g₂).mp (by dsimp only [g₂]; ring)).symm
    have h0 : xSol 1 g₂' = 0 := ((hf_diff_iff h1 0 g₂').mp (by dsimp only [g₂']; ring)).symm
    have hdvd := hA_mod4 h1 g₂ g₂'
    rw [hA_eq_neg_C h1 g₂, hA_eq_neg_C h1 g₂', hx, h0, zero_sub] at hdvd
    rcases hc₀_pm x with hcx | hcx <;> rcases hc₀_pm (x - 1) with hcx1 | hcx1 <;>
      rcases hc₀_pm 0 with hc0 | hc0 <;> rcases hc₀_pm (-1) with hc01 | hc01 <;>
      simp only [hcx, hcx1, hc0, hc01] at hdvd ⊢ <;> omega
  let ε : ℤ := c₀ 0 * c₀ (-1)
  have hε1 : ε = 1 := by
    have hprod : ε ^ p = 1 := by
      have h1 : ∏ x : ZMod p, (c₀ x * c₀ (x - 1)) = ε ^ p := by
        simp_rw [hc₀_step_const]; rw [prod_const, card_univ, ZMod.card]
      have h2' : ∏ x : ZMod p, (c₀ x * c₀ (x - 1)) = 1 := by
        rw [prod_mul_distrib, Fintype.prod_equiv (Equiv.subRight (1 : ZMod p))
          (fun x ↦ c₀ (x - 1)) c₀ (fun _ ↦ rfl), ← sq, ← prod_pow]
        exact prod_eq_one fun x _ ↦ by rcases hc₀_pm x with h | h <;> simp [h]
      exact h1.symm.trans h2'
    rcases (show ε = 1 ∨ ε = -1 by
      dsimp only [ε]; rcases hc₀_pm 0 with h1 | h1 <;> rcases hc₀_pm (-1) with h2' | h2' <;>
        simp only [h1, h2'] <;> omega) with h | h
    · exact h
    · exfalso; rw [h, hp_odd.neg_one_pow] at hprod; omega
  have hc₀_const : ∀ x : ZMod p, c₀ x = c₀ 0 := by
    have hshift : ∀ x : ZMod p, c₀ (x + 1) = c₀ x := fun x ↦ by
      have h := hc₀_step_const (x + 1)
      change c₀ (x + 1) * c₀ (x + 1 - 1) = ε at h; rw [add_sub_cancel_right, hε1] at h
      rcases hc₀_pm (x + 1) with h1 | h1 <;> rcases hc₀_pm x with h2' | h2' <;>
        simp only [h1, h2'] at h ⊢ <;> omega
    have hnat : ∀ n : ℕ, c₀ (n : ZMod p) = c₀ 0 := fun n ↦ by
      induction n with | zero => simp | succ k ih => rw [Nat.cast_succ, hshift, ih]
    exact fun x ↦ by rw [← ZMod.natCast_zmod_val x, hnat]
  have hA_ne_eq : ∀ {g₁ : ZMod p}, g₁ ≠ 0 → ∀ g₂ : ZMod p,
      ∑ pt : ZMod p × ZMod p, A pt * A (pt - (g₁, g₂)) = -1 := fun {g₁} hg₁ g₂ ↦ by
    rw [hA_eq_neg_C hg₁ g₂, hc₀_const (xSol g₁ g₂), hc₀_const (xSol g₁ g₂ - g₁)]
    rcases hc₀_pm 0 with h | h <;> simp [h]
  let a : ZMod p → ℤ := fun x ↦ ∑ y : ZMod p, A (x, y)
  have ha0 : a 0 = 0 := sum_eq_zero fun y _ ↦ (hA_supp (0, y)).2 rfl
  have ha_conv : ∀ g₁ : ZMod p,
      ∑ x : ZMod p, a (g₁ + x) * a x = (if g₁ = 0 then (p : ℤ) ^ 2 else 0) + (-(p : ℤ)) := by
    intro g₁
    rw [Fintype.sum_equiv (Equiv.addLeft g₁) (fun x ↦ a (g₁ + x) * a x) (fun x ↦ a x * a (x - g₁))
      fun x ↦ by change a (g₁ + x) * a x = a (g₁ + x) * a (g₁ + x - g₁); rw [add_sub_cancel_left]]
    have hsum_g2 : ∑ x : ZMod p, a x * a (x - g₁) =
        ∑ g₂ : ZMod p, ∑ pt : ZMod p × ZMod p, A pt * A (pt - (g₁, g₂)) := by
      calc ∑ x : ZMod p, a x * a (x - g₁)
        _ = ∑ x : ZMod p, ∑ y : ZMod p, A (x, y) * (∑ g₂ : ZMod p, A (x - g₁, y - g₂)) :=
            sum_congr rfl fun x _ ↦ by
              dsimp only [a]; rw [sum_mul]
              exact sum_congr rfl fun y _ ↦ congrArg _
                (Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ ↦ rfl).symm
        _ = ∑ x : ZMod p, ∑ g₂ : ZMod p, ∑ y : ZMod p, A (x, y) * A (x - g₁, y - g₂) :=
            sum_congr rfl fun x _ ↦ by simp_rw [mul_sum]; exact sum_comm
        _ = ∑ g₂ : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, A (x, y) * A (x - g₁, y - g₂) := sum_comm
        _ = _ := sum_congr rfl fun g₂ _ ↦
            (Fintype.sum_prod_type (fun pt : ZMod p × ZMod p ↦ A pt * A (pt - (g₁, g₂)))).symm
    rw [hsum_g2]
    by_cases hg₁ : g₁ = 0
    · subst hg₁; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sum_eq_single (0 : ZMod p)]
      · have hC0 : ∑ pt : ZMod p × ZMod p, C pt * C (pt - (0, 0)) = (p : ℤ) := by
          rw [Fintype.sum_prod_type, sum_congr rfl fun x _ ↦ show
              ∑ y : ZMod p, C (x, y) * C ((x, y) - (0, 0)) = 1 by
            rw [sum_eq_single (f x) (fun y _ hy ↦ by
              rw [hC_eq x y, ite_eq_right_iff.mpr fun h ↦ absurd h hy, zero_mul])
              (fun h ↦ absurd (mem_univ _) h)]
            change C (x, f x) * C (x - 0, f x - 0) = 1
            rw [sub_zero, sub_zero, hC_eq x (f x), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            rcases hc₀_pm x with h | h <;> simp [h], sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            mul_one]
        have h0 := hauto 0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
        change (∑ pt, A pt * A (pt - (0, 0))) + (∑ pt, C pt * C (pt - (0, 0))) = (p : ℤ) ^ 2 at h0
        linarith
      · intro g₂ _ hg₂
        have h := hauto (0, g₂)
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (congrArg Prod.snd h0) hg₂,
          hC_auto_zero g₂ hg₂, add_zero] at h; exact h
      · exact fun h ↦ absurd (mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg₁, zero_add]
      simp_rw [hA_ne_eq hg₁]; rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
  have ha_sum : ∑ x : ZMod p, a x = 0 := sq_eq_zero_iff.mp (by
    have h1 : (∑ x : ZMod p, a x) ^ 2 = ∑ g₁ : ZMod p, ∑ x : ZMod p, a (g₁ + x) * a x := by
      rw [sq, sum_mul]
      calc ∑ y : ZMod p, a y * ∑ x : ZMod p, a x
        _ = ∑ x : ZMod p, ∑ y : ZMod p, a y * a x := by simp_rw [mul_sum]; exact sum_comm
        _ = ∑ x : ZMod p, ∑ g₁ : ZMod p, a (g₁ + x) * a x :=
            sum_congr rfl fun x _ ↦ (Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ ↦ rfl).symm
        _ = _ := sum_comm
    rw [h1]; simp_rw [ha_conv]
    rw [sum_add_distrib, sum_ite_eq' univ (0 : ZMod p),
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ _) h, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]; ring)
  obtain ⟨η, j, hη, hj⟩ := normSq_zmod_prime_to_sign hp hp_odd a fun ζ hζ ↦
    char_normSq_of_conv a (-(p : ℤ)) p ha_conv (fun x ↦ ζ ^ x.val) (by simp)
      (zmod_pow_add' hζ.pow_eq_one) (zmod_pow_neg_eq_star hζ.pow_eq_one)
      (zmod_sum_pow_zero hζ hp.one_lt)
  have heval := zmod_prime_eval_of_charSum_eq a 0 (η * p) j ha_sum (by simpa using hj) 0
  rw [ha0, mul_zero, zero_add] at heval
  by_cases hj0 : (0 : ZMod p) = j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h] at heval; rcases hη with rfl | rfl <;> nlinarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0] at heval; rcases hη with rfl | rfl <;> nlinarith

/-- Obstruction for the single-direction / quadratic `p`-line branch of the coupled
`(B, D', A, C)` autocorrelation system on `(ZMod p) × (ZMod p)` (`p ≥ 5` prime). -/
theorem false_of_single_dir_quad_lines {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (B D' A C : ZMod p × ZMod p → ℤ)
    (hD_rng : ∀ v, 0 ≤ D' v ∧ D' v ≤ 2)
    (hA_supp : ∀ v, (B v = 1 → A v = 1 ∨ A v = -1) ∧ (B v ≠ 1 → A v = 0))
    (hC_supp : ∀ v, (D' v = 1 → C v = 1 ∨ C v = -1) ∧ (D' v ≠ 1 → C v = 0))
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0)
    (d₀ : Option (ZMod p)) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (c : Option (ZMod p) → ZMod p)
    (hB_eq : ∀ v, B v = if projDir d₀ v = c d₀ then 0 else 1)
    (hD_eq : ∀ v, D' v = (1 - σ) + σ *
      #((univ.erase d₀ : Finset (Option (ZMod p))).filter fun d ↦ projDir d v = c d)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hcnt_le2 : ∀ v : ZMod p × ZMod p,
      #((univ.erase d₀ : Finset (Option (ZMod p))).filter fun d ↦ projDir d v = c d) ≤ 2 :=
    fun v ↦ by have := hD_rng v; have := hD_eq v; rcases hσ with rfl | rfl <;> omega
  have hD_one_iff : ∀ v : ZMod p × ZMod p, D' v = 1 ↔
      #((univ.erase d₀ : Finset (Option (ZMod p))).filter fun d ↦ projDir d v = c d) = 1 :=
    fun v ↦ by have := hD_eq v; rcases hσ with rfl | rfl <;> omega
  have hfinish : ∀ (L : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (v₀ : ZMod p × ZMod p)
      (b : ZMod p → ZMod p), (∀ pt : ZMod p × ZMod p, projDir d₀ (L pt + v₀) = pt.1 + c d₀) →
      (∀ pt : ZMod p × ZMod p, #((univ : Finset (ZMod p)).filter fun m ↦ pt.2 = m * pt.1 + b m) =
        #((univ.erase d₀ : Finset (Option (ZMod p))).filter fun d ↦ projDir d (L pt + v₀) = c d)) →
      False := fun L v₀ b hproj0 hcnt ↦
    false_of_case1_normalized hp hp5 b
      (fun pt ↦ by rw [hcnt pt]; exact hcnt_le2 (L pt + v₀))
      (fun pt ↦ A (L pt + v₀)) (fun pt ↦ C (L pt + v₀))
      (fun pt ↦ by
        have hB1 : B (L pt + v₀) = 1 ↔ pt.1 ≠ 0 := by
          rw [hB_eq, hproj0 pt]; by_cases hx : pt.1 = 0 <;> simp [hx]
        exact ⟨fun hx ↦ (hA_supp _).1 (hB1.mpr hx), fun hx ↦ (hA_supp _).2 fun h1 ↦ (hB1.mp h1) hx⟩)
      (fun pt ↦ ⟨fun h ↦ (hC_supp _).1 ((hD_one_iff _).mpr (hcnt pt ▸ h)),
        fun h ↦ (hC_supp _).2 fun h1 ↦ h ((hcnt pt).symm ▸ (hD_one_iff _).mp h1)⟩)
      (autocorr_affine_equiv L v₀ A C hauto)
  cases d₀ with
  | none =>
    refine hfinish (AddEquiv.refl _) (c none, 0) (fun m ↦ c (some m) + m * c none) (fun _ ↦ rfl)
      fun ⟨x, y⟩ ↦ Finset.card_bij (fun m _ ↦ some m) ?_ (fun _ _ _ _ h ↦ Option.some.inj h) ?_
    · intro m hm
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨Option.some_ne_none m, mem_univ _⟩, ?_⟩
      have heq : y = m * x + (c (some m) + m * c none) := (mem_filter.mp hm).2
      change (y + 0) - m * (x + c none) = c (some m); linear_combination heq
    · intro d hd; rcases mem_filter.mp hd with ⟨hdne, hproj⟩
      cases d with
      | none => exact absurd rfl (mem_erase.mp hdne).1
      | some m =>
        refine ⟨m, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        change (y + 0) - m * (x + c none) = c (some m) at hproj; linear_combination hproj
  | some m₀ =>
    let L : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) :=
      { toFun := fun v ↦ (v.2, m₀ * v.2 + v.1), invFun := fun u ↦ (u.2 - m₀ * u.1, u.1)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring)
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦
          Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring) }
    let b : ZMod p → ZMod p := fun m ↦
      if m = 0 then c none else -m * (c (some (m₀ + m⁻¹)) - c (some m₀))
    refine hfinish L (0, c (some m₀)) b
      (fun ⟨x, y⟩ ↦ by change (m₀ * y + x + c (some m₀)) - m₀ * (y + 0) = x + c (some m₀); ring)
      fun ⟨x, y⟩ ↦ Finset.card_bij (fun m _ ↦ if m = 0 then none else some (m₀ + m⁻¹)) ?_ ?_ ?_
    · intro m hm; have heq : y = m * x + b m := (mem_filter.mp hm).2
      by_cases hm0 : m = 0
      · subst hm0; simp only [ite_true]
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨(Option.some_ne_none m₀).symm, mem_univ _⟩, ?_⟩
        change y + 0 = c none
        dsimp only [b] at heq; simp only [ite_true, zero_mul, zero_add] at heq; rw [add_zero, heq]
      · simp only [hm0, ite_false]
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun h ↦
          inv_ne_zero hm0 (by linear_combination Option.some.inj h), mem_univ _⟩, ?_⟩
        change (m₀ * y + x + c (some m₀)) - (m₀ + m⁻¹) * (y + 0) = c (some (m₀ + m⁻¹))
        dsimp only [b] at heq; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0] at heq
        have hm1 : m⁻¹ * y = x - (c (some (m₀ + m⁻¹)) - c (some m₀)) := by
          linear_combination congrArg (fun z ↦ m⁻¹ * z) heq +
            (x - (c (some (m₀ + m⁻¹)) - c (some m₀))) * inv_mul_cancel₀ hm0
        linear_combination -hm1
    · intro m₁ _ m₂ _ heq
      by_cases h1 : m₁ = 0 <;> by_cases h2' : m₂ = 0
      · rw [h1, h2']
      · simp only [h1, h2', ite_true, ite_false, reduceCtorEq] at heq
      · simp only [h1, h2', ite_true, ite_false, reduceCtorEq] at heq
      · simp only [h1, h2', ite_false, Option.some.injEq] at heq
        exact inv_injective (by linear_combination heq)
    · intro d hd; rcases mem_filter.mp hd with ⟨hdne, hproj⟩
      cases d with
      | none =>
        refine ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        change y + 0 = c none at hproj
        dsimp only [b]; simp only [ite_true, zero_mul, zero_add]; linear_combination hproj
      | some m =>
        have hsub : m - m₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_erase.mp hdne).1 (congrArg some h)
        let m' : ZMod p := (m - m₀)⁻¹; have hm'0 : m' ≠ 0 := inv_ne_zero hsub
        have hm_eq : m₀ + m'⁻¹ = m := by dsimp only [m']; rw [inv_inv]; ring
        refine ⟨m', mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [hm'0, hm_eq]⟩
        change (m₀ * y + x + c (some m₀)) - m * (y + 0) = c (some m) at hproj
        dsimp only [b]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm'0, hm_eq]
        have h1 : (m - m₀) * y = x - (c (some m) - c (some m₀)) := by linear_combination -hproj
        have h2' := congrArg (fun z ↦ m' * z) h1
        have h3 : m' * ((m - m₀) * y) = y := by
          dsimp only [m']; rw [← mul_assoc, inv_mul_cancel₀ hsub, one_mul]
        rw [h3] at h2'; linear_combination h2'

end Case1

/-! ### Section 3: Case 2 ($N_D = 0$) and Subcase 3a (Concurrent Pencils Parity Obstruction) -/

section Case2And3a

/-- Obstruction for the constant-support branch `D' ≡ 1` of the coupled `(B, D', A, C)`
autocorrelation system on `(ZMod p) × (ZMod p)` (`p ≥ 5` prime). -/
theorem false_of_constant_support {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (B D' A C : ZMod p × ZMod p → ℤ)
    (hB_rng : ∀ v, 0 ≤ B v ∧ B v ≤ 2)
    (hA_supp : ∀ v, (B v = 1 → A v = 1 ∨ A v = -1) ∧ (B v ≠ 1 → A v = 0))
    (hC_supp : ∀ v, (D' v = 1 → C v = 1 ∨ C v = -1) ∧ (D' v ≠ 1 → C v = 0))
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0)
    (hD1 : ∀ v, D' v = 1) (ε₀ : ℤ) (hε₀ : ε₀ = 1 ∨ ε₀ = -1) (c₀ : ZMod p)
    (hB_char : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir none v).val = (ε₀ * p : ℂ) * ζ ^ c₀.val) :
    False := by
  have hC_sq : ∑ v : ZMod p × ZMod p, C v * C (v - 0) = (p : ℤ) ^ 2 := by
    rw [sum_congr rfl fun v _ ↦ show C v * C (v - 0) = 1 by
        rw [sub_zero]; rcases (hC_supp v).1 (hD1 v) with h | h <;> simp [h],
      sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; ring
  have hA_sq : ∑ v : ZMod p × ZMod p, A v * A (v - 0) = 0 := by
    have h0 := hauto 0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hC_sq] at h0; linarith
  have hB_even : ∀ v : ZMod p × ZMod p, B v = 2 * (B v / 2) := fun v ↦ by
    have hA0 : A v = 0 := by
      have hv := (sum_eq_zero_iff_of_nonneg fun u _ ↦ by
        rw [sub_zero]; exact mul_self_nonneg (A u)).mp hA_sq v (mem_univ v)
      rw [sub_zero] at hv; exact mul_self_eq_zero.mp hv
    have hne1 : B v ≠ 1 := fun h1 ↦ by rcases (hA_supp v).1 h1 with h | h <;> linarith
    have := hB_rng v; omega
  have hζ := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  exact not_two_mul_charSum_eq_prime_mul_pow hp (hp.odd_of_ne_two (by omega)) hζ
    (fun x ↦ ∑ y : ZMod p, B (x, y) / 2) hε₀ c₀ (by
      rw [← hB_char _ hζ, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only [projDir_none]; rw [Int.cast_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      have h2 : (B (x, y) : ℂ) = 2 * ((B (x, y) / 2 : ℤ) : ℂ) := by exact_mod_cast hB_even (x, y)
      rw [h2]; ring)

private lemma sum_on_line_formula {p : ℕ} [NeZero p] (hp : p.Prime)
    (S : Finset (Option (ZMod p))) (ε : Option (ZMod p) → ℤ) (c : Option (ZMod p) → ZMod p)
    (F : ZMod p × ZMod p → ℤ) (hF : ∀ v, F v = 1 + ∑ d ∈ S, if projDir d v = c d then ε d else 0)
    {d₀ : Option (ZMod p)} (hd₀ : d₀ ∈ S) :
    ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun v ↦ projDir d₀ v = c d₀), F v =
      (p : ℤ) * (1 + ε d₀) + ((∑ d ∈ S, ε d) - ε d₀) := by
  let L : Finset (ZMod p × ZMod p) := univ.filter fun v ↦ projDir d₀ v = c d₀
  have hcardL : #L = p := card_projDir_eq d₀ (c d₀)
  calc ∑ v ∈ L, F v
    _ = (p : ℤ) + ∑ d ∈ S, ∑ v ∈ L, (if projDir d v = c d then ε d else 0) := by
        rw [sum_congr rfl fun v _ ↦ hF v, sum_add_distrib, sum_const, hcardL, nsmul_eq_mul,
          mul_one, sum_comm]
    _ = (p : ℤ) + ∑ d ∈ S, (if d = d₀ then (p : ℤ) * ε d₀ else ε d) := congrArg _ <|
        sum_congr rfl fun d _ ↦ by
          by_cases hdd : d = d₀
          · subst hdd; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hv).2 h,
              sum_const, hcardL, nsmul_eq_mul]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdd, ← sum_filter, sum_const, filter_filter,
              card_inter_lines hp (Ne.symm hdd), one_smul]
    _ = (p : ℤ) * (1 + ε d₀) + ((∑ d ∈ S, ε d) - ε d₀) := by
        have hsplit : ∑ d ∈ S, (if d = d₀ then (p : ℤ) * ε d₀ else ε d) =
            (p : ℤ) * ε d₀ + ∑ d ∈ S.erase d₀, ε d := by
          rw [← add_sum_erase _ _ hd₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact congrArg _ (sum_congr rfl fun d hd ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hd).1)
        have hsum_erase : ∑ d ∈ S.erase d₀, ε d = (∑ d ∈ S, ε d) - ε d₀ := by
          have := add_sum_erase S ε hd₀; linarith
        rw [hsplit, hsum_erase]; ring

private lemma eq_of_sum_pair_gt {α : Type*} {L : Finset α} {f : α → ℤ} {k : ℤ}
    (hf : ∀ x ∈ L, 0 ≤ f x) (hsum : ∑ x ∈ L, f x = k) {u v : α} (hu : u ∈ L) (hv : v ∈ L)
    (hgt : k < f u + f v) : u = v := by
  classical
  by_contra hne
  have hsub : ({u, v} : Finset α) ⊆ L := fun w hw ↦ by
    rcases mem_insert.mp hw with rfl | hw
    · exact hu
    · rw [mem_singleton.mp hw]; exact hv
  have hge := sum_le_sum_of_subset_of_nonneg (f := f) hsub fun w hw _ ↦ hf w hw
  rw [sum_pair hne, hsum] at hge; omega

private lemma card_star_shift_inter {p : ℕ} [NeZero p] (hp : p.Prime)
    (S : Finset (Option (ZMod p))) (c : Option (ZMod p) → ZMod p) (p₀ g : ZMod p × ZMod p)
    (hp₀ : ∀ d ∈ S, projDir d p₀ = c d) (hg : ∀ d ∈ S, projDir d g ≠ 0) :
    #((univ : Finset (ZMod p × ZMod p)).filter fun v ↦
        (v ≠ p₀ ∧ ∃ d ∈ S, projDir d v = c d) ∧
        (v - g ≠ p₀ ∧ ∃ d' ∈ S, projDir d' (v - g) = c d')) =
      #((S ×ˢ S).filter fun q ↦ q.1 ≠ q.2) := by
  refine Finset.card_bij
    (fun v hv ↦ (Classical.choose (mem_filter.mp hv).2.1.2,
      Classical.choose (mem_filter.mp hv).2.2.2)) ?_ ?_ ?_
  · intro v hv
    have hd1 := Classical.choose_spec (mem_filter.mp hv).2.1.2
    have hd2 := Classical.choose_spec (mem_filter.mp hv).2.2.2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hd1.1, hd2.1⟩, fun heq ↦ ?_⟩
    dsimp only at heq; have := hd2.2; rw [← heq, projDir_sub, hd1.2] at this
    exact hg _ hd1.1 (by linear_combination -this)
  · intro v₁ hv₁ v₂ hv₂ heq
    let d₂ := Classical.choose (mem_filter.mp hv₁).2.2.2
    have hd1₁ := Classical.choose_spec (mem_filter.mp hv₁).2.1.2
    have hd2₁ := Classical.choose_spec (mem_filter.mp hv₁).2.2.2
    have hd1₂ := Classical.choose_spec (mem_filter.mp hv₂).2.1.2
    have hd2₂ := Classical.choose_spec (mem_filter.mp hv₂).2.2.2
    have hp1 := Prod.mk.inj heq
    have hne : Classical.choose (mem_filter.mp hv₁).2.1.2 ≠ d₂ := fun h ↦ by
      have : projDir d₂ (v₁ - g) = c d₂ := hd2₁.2
      rw [← h, projDir_sub, hd1₁.2] at this
      exact hg _ hd1₁.1 (by linear_combination -this)
    refine (dirPairEquiv hp hne).injective (Prod.ext ?_ ?_)
    · change projDir _ v₁ = projDir _ v₂; rw [hd1₁.2, hp1.1, hd1₂.2]
    · change projDir d₂ v₁ = projDir d₂ v₂
      have ha : projDir d₂ v₁ = c d₂ + projDir d₂ g := by
        have : projDir d₂ (v₁ - g) = c d₂ := hd2₁.2
        rw [projDir_sub] at this; linear_combination this
      have hb : projDir d₂ v₂ = c d₂ + projDir d₂ g := by
        have := hd2₂.2; rw [← hp1.2, projDir_sub] at this; linear_combination this
      rw [ha, hb]
  · rintro ⟨d₁, d₂⟩ hq
    rcases mem_filter.mp hq with ⟨hprod, hne12⟩; rcases mem_product.mp hprod with ⟨hd₁, hd₂⟩
    let v := (dirPairEquiv hp hne12).symm (c d₁, c d₂ + projDir d₂ g)
    have hv12 : projDir d₁ v = c d₁ ∧ projDir d₂ v = c d₂ + projDir d₂ g :=
      Prod.mk.inj ((dirPairEquiv hp hne12).apply_symm_apply _)
    have hv2 : projDir d₂ (v - g) = c d₂ := by rw [projDir_sub, hv12.2, add_sub_cancel_right]
    have hv_ne : v ≠ p₀ := fun h ↦ by
      have := hv2; rw [h, projDir_sub, hp₀ d₂ hd₂] at this
      exact hg d₂ hd₂ (by linear_combination -this)
    have hvg_ne : v - g ≠ p₀ := fun h ↦ by
      have hv_eq : v = p₀ + g := by linear_combination h
      have := hv12.1; rw [hv_eq, projDir_add, hp₀ d₁ hd₁] at this
      exact hg d₁ hd₁ (by linear_combination this)
    have hv_mem : v ∈ (univ : Finset (ZMod p × ZMod p)).filter fun v ↦
        (v ≠ p₀ ∧ ∃ d ∈ S, projDir d v = c d) ∧
        (v - g ≠ p₀ ∧ ∃ d' ∈ S, projDir d' (v - g) = c d') :=
      mem_filter.mpr ⟨mem_univ _, ⟨hv_ne, d₁, hd₁, hv12.1⟩, ⟨hvg_ne, d₂, hd₂, hv2⟩⟩
    refine ⟨v, hv_mem, Prod.ext ?_ ?_⟩
    · by_contra hne'; have hspec := Classical.choose_spec (mem_filter.mp hv_mem).2.1.2
      exact hv_ne ((dirPairEquiv hp hne').injective
        (Prod.ext (hspec.2.trans (hp₀ _ hspec.1).symm) (hv12.1.trans (hp₀ d₁ hd₁).symm)))
    · by_contra hne'; have hspec := Classical.choose_spec (mem_filter.mp hv_mem).2.2.2
      exact hvg_ne ((dirPairEquiv hp hne').injective
        (Prod.ext (hspec.2.trans (hp₀ _ hspec.1).symm) (hv2.trans (hp₀ d₂ hd₂).symm)))

private lemma even_card_offdiag {p : ℕ} (s : Finset (Option (ZMod p))) :
    Even #((s ×ˢ s).filter fun q ↦ q.1 ≠ q.2) := by
  have hdiag : #((s ×ˢ s).filter fun q ↦ q.1 = q.2) = #s :=
    Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).1)
      (fun q₁ hq₁ q₂ hq₂ h ↦ Prod.ext h ((mem_filter.mp hq₁).2.symm.trans
        (h.trans (mem_filter.mp hq₂).2)))
      (fun x hx ↦ ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
  have htot := card_filter_add_card_filter_not (s := s ×ˢ s) (p := fun q ↦ q.1 ≠ q.2)
  simp only [not_ne_iff] at htot; rw [hdiag, card_product] at htot
  have hmul : #((s ×ˢ s).filter fun q ↦ q.1 ≠ q.2) = #s * (#s - 1) := by
    rcases Nat.eq_zero_or_pos #s with h0 | hpos
    · simp only [h0, mul_zero] at htot ⊢; omega
    · have : #s * #s = #s * (#s - 1) + #s := by
        have h1 : #s = (#s - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        conv_lhs => rw [h1, mul_add, mul_one, ← h1]
      omega
  rw [hmul]
  rcases Nat.even_or_odd #s with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (#s - 1), by rw [hk]; ring⟩
  · exact ⟨#s * k, by rw [hk, Nat.add_sub_cancel]; ring⟩

/-- Obstruction for the concurrent-pencils branch of the coupled `(B, D', A, C)`
autocorrelation system on `(ZMod p) × (ZMod p)` (`p ≥ 5` prime). -/
theorem false_of_concurrent_pencils {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (B D' A C : ZMod p × ZMod p → ℤ)
    (hB_rng : ∀ v, 0 ≤ B v ∧ B v ≤ 2) (hD_rng : ∀ v, 0 ≤ D' v ∧ D' v ≤ 2)
    (hA_supp : ∀ v, (B v = 1 → A v = 1 ∨ A v = -1) ∧ (B v ≠ 1 → A v = 0))
    (hC_supp : ∀ v, (D' v = 1 → C v = 1 ∨ C v = -1) ∧ (D' v ≠ 1 → C v = 0))
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0)
    (S_B S_D : Finset (Option (ZMod p)))
    (hdisj : Disjoint S_B S_D) (hND_ge2 : 2 ≤ #S_D) (hNB_ge3 : 3 ≤ #S_B)
    (ε : Option (ZMod p) → ℤ) (hε : ∀ d, ε d = 1 ∨ ε d = -1) (c : Option (ZMod p) → ZMod p)
    (hsumB : ∑ d ∈ S_B, ε d = -1) (hsumD : ∑ d ∈ S_D, ε d = 0)
    (hB_eq : ∀ v, B v = 1 + ∑ d ∈ S_B, if projDir d v = c d then ε d else 0)
    (hD_eq : ∀ v, D' v = 1 + ∑ d ∈ S_D, if projDir d v = c d then ε d else 0) : False := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let SB_pos := S_B.filter fun d ↦ ε d = 1; let SB_neg := S_B.filter fun d ↦ ε d = -1
  let SD_pos := S_D.filter fun d ↦ ε d = 1; let SD_neg := S_D.filter fun d ↦ ε d = -1
  have hpart : ∀ S : Finset (Option (ZMod p)),
      #(S.filter fun d ↦ ε d = 1) + #(S.filter fun d ↦ ε d = -1) = #S ∧
      (#(S.filter fun d ↦ ε d = 1) : ℤ) - (#(S.filter fun d ↦ ε d = -1) : ℤ) =
        ∑ d ∈ S, ε d := fun S ↦ by
    have hdp : Disjoint (S.filter fun d ↦ ε d = 1) (S.filter fun d ↦ ε d = -1) := by
      rw [disjoint_filter]; intro d _ h1 h2; omega
    have hun : (S.filter fun d ↦ ε d = 1) ∪ (S.filter fun d ↦ ε d = -1) = S := by
      ext d; simp only [mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hd ↦ (hε d).imp (fun h1 ↦ ⟨hd, h1⟩) (fun h1 ↦ ⟨hd, h1⟩)⟩
    refine ⟨by rw [← card_union_of_disjoint hdp, hun], ?_⟩
    conv_rhs => rw [← hun]
    rw [sum_union hdp,
      show ∑ d ∈ S.filter fun d ↦ ε d = 1, ε d = (#(S.filter fun d ↦ ε d = 1) : ℤ) by
        rw [sum_congr rfl fun d hd ↦ (mem_filter.mp hd).2, sum_const, nsmul_eq_mul, mul_one],
      show ∑ d ∈ S.filter fun d ↦ ε d = -1, ε d = -(#(S.filter fun d ↦ ε d = -1) : ℤ) by
        rw [sum_congr rfl fun d hd ↦ (mem_filter.mp hd).2, sum_const, nsmul_eq_mul]; ring]; ring
  have hB_pn : #SB_pos + #SB_neg = #S_B ∧ (#SB_pos : ℤ) - (#SB_neg : ℤ) = -1 := by
    simpa only [SB_pos, SB_neg, hsumB] using hpart S_B
  have hD_pn : #SD_pos + #SD_neg = #S_D ∧ (#SD_pos : ℤ) - (#SD_neg : ℤ) = 0 := by
    simpa only [SD_pos, SD_neg, hsumD] using hpart S_D
  have hSB_pos_ge1 : 1 ≤ #SB_pos := by omega
  have hB_neg_zero : ∀ d ∈ SB_neg, ∀ v, projDir d v = c d → B v = 0 := fun d hd v hv ↦ by
    have hsum := sum_on_line_formula hp S_B ε c B hB_eq (mem_filter.mp hd).1
    rw [hsumB, (mem_filter.mp hd).2] at hsum
    exact (sum_eq_zero_iff_of_nonneg fun u _ ↦ (hB_rng u).1).mp (by linarith) v
      (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hB_pos_uniq : ∀ d ∈ SB_pos, ∀ u v,
      projDir d u = c d → projDir d v = c d → B u = 0 → B v = 0 → u = v :=
    fun d hd u v hu hv hBu hBv ↦ eq_of_sum_pair_gt (f := fun w ↦ 2 - B w) (k := 2)
      (fun w _ ↦ by linarith [(hB_rng w).2]) (by
        have hsum := sum_on_line_formula hp S_B ε c B hB_eq (mem_filter.mp hd).1
        rw [hsumB, (mem_filter.mp hd).2] at hsum
        rw [sum_sub_distrib, sum_const, card_projDir_eq, nsmul_eq_mul]; linarith)
      (mem_filter.mpr ⟨mem_univ _, hu⟩) (mem_filter.mpr ⟨mem_univ _, hv⟩) (by omega)
  obtain ⟨dB1, hdB1⟩ := card_pos.mp (by omega : 0 < #SB_pos)
  obtain ⟨dB2, hdB2, dB2', hdB2', hdB2_ne⟩ := one_lt_card.mp (by omega : 1 < #SB_neg)
  have hdB12 : dB1 ≠ dB2 := fun h ↦ by
    have h1 := (mem_filter.mp hdB1).2; have h2 := (mem_filter.mp hdB2).2; rw [h] at h1; omega
  let w₀ : ZMod p × ZMod p := (dirPairEquiv hp hdB12).symm (c dB1, c dB2)
  have hw₀_12 : projDir dB1 w₀ = c dB1 ∧ projDir dB2 w₀ = c dB2 :=
    Prod.mk.inj ((dirPairEquiv hp hdB12).apply_symm_apply (c dB1, c dB2))
  have hw₀_neg : ∀ d ∈ SB_neg, projDir d w₀ = c d := fun d hd ↦ by
    have hne : dB1 ≠ d := fun h ↦ by
      have h1 := (mem_filter.mp hdB1).2; have h2 := (mem_filter.mp hd).2; rw [h] at h1; omega
    let w := (dirPairEquiv hp hne).symm (c dB1, c d)
    have hw : projDir dB1 w = c dB1 ∧ projDir d w = c d :=
      Prod.mk.inj ((dirPairEquiv hp hne).apply_symm_apply (c dB1, c d))
    rw [← hB_pos_uniq dB1 hdB1 w w₀ hw.1 hw₀_12.1
      (hB_neg_zero d hd w hw.2) (hB_neg_zero dB2 hdB2 w₀ hw₀_12.2)]; exact hw.2
  have hw₀_all : ∀ d ∈ S_B, projDir d w₀ = c d := fun d hd ↦ by
    rcases hε d with h1 | h1
    · have hne1 : d ≠ dB2 := fun h ↦ by have h2 := (mem_filter.mp hdB2).2; rw [h] at h1; omega
      have hne2 : d ≠ dB2' := fun h ↦ by have h2 := (mem_filter.mp hdB2').2; rw [h] at h1; omega
      let w1 := (dirPairEquiv hp hne1).symm (c d, c dB2)
      let w2 := (dirPairEquiv hp hne2).symm (c d, c dB2')
      have hw1 : projDir d w1 = c d ∧ projDir dB2 w1 = c dB2 :=
        Prod.mk.inj ((dirPairEquiv hp hne1).apply_symm_apply (c d, c dB2))
      have hw2 : projDir d w2 = c d ∧ projDir dB2' w2 = c dB2' :=
        Prod.mk.inj ((dirPairEquiv hp hne2).apply_symm_apply (c d, c dB2'))
      have heq12 := hB_pos_uniq d (mem_filter.mpr ⟨hd, h1⟩) w1 w2 hw1.1 hw2.1
        (hB_neg_zero dB2 hdB2 w1 hw1.2) (hB_neg_zero dB2' hdB2' w2 hw2.2)
      have heq_w0 : w1 = w₀ := (dirPairEquiv hp hdB2_ne).injective (Prod.ext
        (hw1.2.trans (hw₀_neg dB2 hdB2).symm) ((heq12 ▸ hw2.2).trans (hw₀_neg dB2' hdB2').symm))
      rw [← heq_w0]; exact hw1.1
    · exact hw₀_neg d (mem_filter.mpr ⟨hd, h1⟩)
  have hD_neg_uniq : ∀ d ∈ SD_neg, ∀ v, projDir d v = c d → D' v ≠ 2 ∧
      ∀ u, projDir d u = c d → D' v = 1 → D' u = 1 → u = v := fun d hd v hv ↦ by
    let L := (univ : Finset (ZMod p × ZMod p)).filter fun w ↦ projDir d w = c d
    have hsum1 : ∑ w ∈ L, D' w = 1 := by
      have hsum := sum_on_line_formula hp S_D ε c D' hD_eq (mem_filter.mp hd).1
      rw [hsumD, (mem_filter.mp hd).2] at hsum; change ∑ w ∈ L, D' w = _ at hsum; linarith
    exact ⟨fun h2 ↦ by
        have hle := single_le_sum (f := D') (fun w _ ↦ (hD_rng w).1)
          (mem_filter.mpr ⟨mem_univ _, hv⟩ : v ∈ L)
        linarith,
      fun u hu hDv hDu ↦ eq_of_sum_pair_gt (fun w _ ↦ (hD_rng w).1) hsum1
        (mem_filter.mpr ⟨mem_univ _, hu⟩) (mem_filter.mpr ⟨mem_univ _, hv⟩) (by omega)⟩
  have hD_pos_uniq : ∀ d ∈ SD_pos, ∀ v, projDir d v = c d → D' v ≠ 0 ∧
      ∀ u, projDir d u = c d → D' v = 1 → D' u = 1 → u = v := fun d hd v hv ↦ by
    let L := (univ : Finset (ZMod p × ZMod p)).filter fun w ↦ projDir d w = c d
    have hsum1 : ∑ w ∈ L, (2 - D' w) = 1 := by
      have hsum := sum_on_line_formula hp S_D ε c D' hD_eq (mem_filter.mp hd).1
      rw [hsumD, (mem_filter.mp hd).2] at hsum; change ∑ w ∈ L, D' w = _ at hsum
      rw [sum_sub_distrib, sum_const, card_projDir_eq, nsmul_eq_mul]; linarith
    exact ⟨fun h0 ↦ by
        have hle := single_le_sum (f := fun w ↦ 2 - D' w)
          (fun w _ ↦ by linarith [(hD_rng w).2]) (mem_filter.mpr ⟨mem_univ _, hv⟩ : v ∈ L)
        linarith,
      fun u hu hDv hDu ↦ eq_of_sum_pair_gt (fun w _ ↦ by linarith [(hD_rng w).2]) hsum1
        (mem_filter.mpr ⟨mem_univ _, hu⟩) (mem_filter.mpr ⟨mem_univ _, hv⟩) (by omega)⟩
  obtain ⟨dD1, hdD1⟩ := card_pos.mp (by omega : 0 < #SD_pos)
  obtain ⟨dD2, hdD2⟩ := card_pos.mp (by omega : 0 < #SD_neg)
  have hdD12 : dD1 ≠ dD2 := fun h ↦ by
    have h1 := (mem_filter.mp hdD1).2; have h2 := (mem_filter.mp hdD2).2; rw [h] at h1; omega
  let v₀ : ZMod p × ZMod p := (dirPairEquiv hp hdD12).symm (c dD1, c dD2)
  have hv₀_12 := Prod.mk.inj ((dirPairEquiv hp hdD12).apply_symm_apply (c dD1, c dD2))
  have hDv₀ : D' v₀ = 1 := by
    have := (hD_pos_uniq dD1 hdD1 v₀ hv₀_12.1).1; have := (hD_neg_uniq dD2 hdD2 v₀ hv₀_12.2).1
    have := hD_rng v₀; omega
  have hv₀_all : ∀ d ∈ S_D, projDir d v₀ = c d := fun d hd ↦ by
    rcases hε d with h1 | h1
    · have hne : d ≠ dD2 := fun h ↦ by have h2 := (mem_filter.mp hdD2).2; rw [h] at h1; omega
      let w := (dirPairEquiv hp hne).symm (c d, c dD2)
      have hw := Prod.mk.inj ((dirPairEquiv hp hne).apply_symm_apply (c d, c dD2))
      have hDw : D' w = 1 := by
        have := (hD_pos_uniq d (mem_filter.mpr ⟨hd, h1⟩) w hw.1).1
        have := (hD_neg_uniq dD2 hdD2 w hw.2).1; have := hD_rng w; omega
      rw [← (hD_neg_uniq dD2 hdD2 v₀ hv₀_12.2).2 w hw.2 hDv₀ hDw]; exact hw.1
    · have hne : dD1 ≠ d := fun h ↦ by have h2 := (mem_filter.mp hdD1).2; rw [h] at h2; omega
      let w := (dirPairEquiv hp hne).symm (c dD1, c d)
      have hw := Prod.mk.inj ((dirPairEquiv hp hne).apply_symm_apply (c dD1, c d))
      have hDw : D' w = 1 := by
        have := (hD_pos_uniq dD1 hdD1 w hw.1).1
        have := (hD_neg_uniq d (mem_filter.mpr ⟨hd, h1⟩) w hw.2).1; have := hD_rng w; omega
      rw [← (hD_pos_uniq dD1 hdD1 v₀ hv₀_12.1).2 w hw.1 hDv₀ hDw]; exact hw.2
  have hpencil_ne : ∀ (S : Finset (Option (ZMod p))) (p₀ v : ZMod p × ZMod p),
      (∀ d ∈ S, projDir d p₀ = c d) → v ≠ p₀ →
      ((1 + ∑ d ∈ S, if projDir d v = c d then ε d else 0) = 1 ↔
        ∀ d ∈ S, projDir d v ≠ c d) := fun S p₀ v hp₀ hv ↦ by
    by_cases hex : ∃ d ∈ S, projDir d v = c d
    · obtain ⟨d, hd, hdv⟩ := hex
      rw [sum_eq_single d (fun d' hd' hne ↦ ite_eq_right_iff.mpr fun hdv' ↦ (hv
          ((dirPairEquiv hp hne).injective (Prod.ext
            (hdv'.trans (hp₀ d' hd').symm) (hdv.trans (hp₀ d hd).symm)))).elim)
        (fun h ↦ absurd hd h), ite_eq_left_iff.mpr fun h ↦ absurd hdv h]
      exact ⟨fun h1 ↦ by rcases hε d with h | h <;> omega, fun hall ↦ absurd hdv (hall d hd)⟩
    · push Not at hex
      rw [sum_eq_zero fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ (hex d hd h).elim]
      exact ⟨fun _ d hd ↦ hex d hd, fun _ ↦ add_zero 1⟩
  let U_B : Finset (ZMod p × ZMod p) := univ.filter fun v ↦ ∃ d ∈ S_B, projDir d v = c d
  let U_D : Finset (ZMod p × ZMod p) := univ.filter fun v ↦ v ≠ v₀ ∧ ∃ d ∈ S_D, projDir d v = c d
  have hB_one_iff : ∀ v : ZMod p × ZMod p, B v = 1 ↔ v ∉ U_B := fun v ↦ by
    rw [hB_eq]; simp only [U_B, mem_filter, mem_univ, true_and, not_exists, not_and]
    by_cases hv : v = w₀
    · subst hv
      rw [sum_congr rfl fun d hd ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hw₀_all d hd) h, hsumB]
      exact ⟨by omega, fun h ↦ absurd (hw₀_all dB1 (mem_filter.mp hdB1).1)
        (h dB1 (mem_filter.mp hdB1).1)⟩
    · exact hpencil_ne S_B w₀ v hw₀_all hv
  have hD_one_iff : ∀ v : ZMod p × ZMod p, D' v = 1 ↔ v ∉ U_D := fun v ↦ by
    rw [hD_eq]; simp only [U_D, mem_filter, mem_univ, true_and, not_and, not_exists]
    by_cases hv : v = v₀
    · subst hv
      rw [sum_congr rfl fun d hd ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hv₀_all d hd) h, hsumD]; simp
    · exact (hpencil_ne S_D v₀ v hv₀_all hv).trans ⟨fun h _ ↦ h, fun h ↦ h hv⟩
  obtain ⟨g, hg0, hgdB1, hgd_ne⟩ := exists_ker_projDir hp dB1
  have hcard_compl : ∀ S : Finset (ZMod p × ZMod p),
      (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∉ S ∧ v - g ∉ S) : ℤ) =
        (p : ℤ) ^ 2 - 2 * (#S : ℤ) +
          (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ S ∧ v - g ∈ S) : ℤ) := fun S ↦ by
    have hS1 : ∑ v : ZMod p × ZMod p, (if v ∈ S then (1 : ℤ) else 0) = (#S : ℤ) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have hS2 : ∑ v : ZMod p × ZMod p, (if v - g ∈ S then (1 : ℤ) else 0) = (#S : ℤ) :=
      (Fintype.sum_equiv (Equiv.subRight g) (fun v ↦ if v - g ∈ S then (1 : ℤ) else 0)
        (fun v ↦ if v ∈ S then (1 : ℤ) else 0) fun _ ↦ rfl).trans hS1
    rw [show (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∉ S ∧ v - g ∉ S) : ℤ) =
        ∑ v : ZMod p × ZMod p, if v ∉ S ∧ v - g ∉ S then (1 : ℤ) else 0 by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one],
      show (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ S ∧ v - g ∈ S) : ℤ) =
        ∑ v : ZMod p × ZMod p, if v ∈ S ∧ v - g ∈ S then (1 : ℤ) else 0 by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]]
    simp_rw [show ∀ v : ZMod p × ZMod p, (if v ∉ S ∧ v - g ∉ S then (1 : ℤ) else 0) =
        1 - (if v ∈ S then 1 else 0) - (if v - g ∈ S then 1 else 0) +
          (if v ∈ S ∧ v - g ∈ S then 1 else 0) from fun v ↦ by
      by_cases h1 : v ∈ S <;> by_cases h2 : v - g ∈ S <;> simp [h1, h2]]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one, hS1, hS2]; push_cast; ring
  have hUB_inter : #((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ U_B ∧ v - g ∈ U_B) =
      p + #((S_B.erase dB1 ×ˢ S_B.erase dB1).filter fun q ↦ q.1 ≠ q.2) := by
    let T := (univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ U_B ∧ v - g ∈ U_B
    have hT1 : T.filter (fun v ↦ projDir dB1 v = c dB1) =
        (univ : Finset (ZMod p × ZMod p)).filter fun v ↦ projDir dB1 v = c dB1 := by
      ext v; simp only [T, U_B, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨⟨dB1, (mem_filter.mp hdB1).1, hv⟩,
        ⟨dB1, (mem_filter.mp hdB1).1, by rw [projDir_sub, hv, hgdB1, sub_zero]⟩⟩, hv⟩⟩
    have hT2 : T.filter (fun v ↦ projDir dB1 v ≠ c dB1) =
        (univ : Finset (ZMod p × ZMod p)).filter fun v ↦
          (v ≠ w₀ ∧ ∃ d ∈ S_B.erase dB1, projDir d v = c d) ∧
          (v - g ≠ w₀ ∧ ∃ d' ∈ S_B.erase dB1, projDir d' (v - g) = c d') := by
      ext v; simp only [T, U_B, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨d₁, hd₁, h1⟩, ⟨d₂, hd₂, h2⟩⟩, hne0⟩ ↦
        ⟨⟨fun h ↦ hne0 (h ▸ hw₀_all dB1 (mem_filter.mp hdB1).1),
          d₁, mem_erase.mpr ⟨fun h ↦ hne0 (h ▸ h1), hd₁⟩, h1⟩,
          ⟨fun h ↦ hne0 (by
            have : projDir dB1 (v - g) = c dB1 := h ▸ hw₀_all dB1 (mem_filter.mp hdB1).1
            rw [projDir_sub, hgdB1, sub_zero] at this; exact this),
          d₂, mem_erase.mpr ⟨fun h ↦ hne0 (by rw [h, projDir_sub, hgdB1, sub_zero] at h2; exact h2),
            hd₂⟩, h2⟩⟩,
        fun ⟨⟨hv_ne, ⟨d₁, hd₁, h1⟩⟩, ⟨_, ⟨d₂, hd₂, h2⟩⟩⟩ ↦
          ⟨⟨⟨d₁, (mem_erase.mp hd₁).2, h1⟩, ⟨d₂, (mem_erase.mp hd₂).2, h2⟩⟩, fun hL0 ↦
            hv_ne ((dirPairEquiv hp (mem_erase.mp hd₁).1).injective (Prod.ext
              (h1.trans (hw₀_all d₁ (mem_erase.mp hd₁).2).symm)
              (hL0.trans (hw₀_all dB1 (mem_filter.mp hdB1).1).symm)))⟩⟩
    rw [show #((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ U_B ∧
      v - g ∈ U_B) = #T from rfl,
      ← card_filter_add_card_filter_not (s := T) (p := fun v ↦ projDir dB1 v = c dB1),
      hT1, card_projDir_eq, hT2]
    exact congrArg (p + ·) (card_star_shift_inter hp (S_B.erase dB1) c w₀ g
      (fun d hd ↦ hw₀_all d (mem_erase.mp hd).2) (fun d hd ↦ hgd_ne d (mem_erase.mp hd).1))
  have hUD_inter : #((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ U_D ∧ v - g ∈ U_D) =
      #((S_D ×ˢ S_D).filter fun q ↦ q.1 ≠ q.2) := by
    rw [show ((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∈ U_D ∧ v - g ∈ U_D) =
        (univ : Finset (ZMod p × ZMod p)).filter fun v ↦
          (v ≠ v₀ ∧ ∃ d ∈ S_D, projDir d v = c d) ∧
          (v - g ≠ v₀ ∧ ∃ d' ∈ S_D, projDir d' (v - g) = c d') by
      ext v; simp only [U_D, mem_filter, mem_univ, true_and]]
    exact card_star_shift_inter hp S_D c v₀ g hv₀_all fun d hd ↦
      hgd_ne d fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ (mem_filter.mp hdB1).1) hd
  have hparity : ∀ (F : ZMod p × ZMod p → ℤ) (S : Finset (ZMod p × ZMod p)),
      (∀ v, (v ∉ S → F v = 1 ∨ F v = -1) ∧ (v ∈ S → F v = 0)) →
      (2 : ℤ) ∣ (∑ v : ZMod p × ZMod p, F v * F (v - g)) -
        (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∉ S ∧ v - g ∉ S) : ℤ) :=
    fun F S hF ↦ by
      rw [show (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∉ S ∧ v - g ∉ S) : ℤ) =
          ∑ v : ZMod p × ZMod p, if v ∉ S ∧ v - g ∉ S then (1 : ℤ) else 0 by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one], ← sum_sub_distrib]
      refine Finset.dvd_sum fun v _ ↦ ?_
      by_cases h1 : v ∈ S <;> by_cases h2 : v - g ∈ S
      · simp [h1, (hF v).2 h1]
      · simp [h1, (hF v).2 h1]
      · simp [h2, (hF (v - g)).2 h2]
      · simp only [h1, h2, not_false_eq_true, and_self, ite_true]
        rcases (hF v).1 h1 with ha | ha <;> rcases (hF (v - g)).1 h2 with hb | hb <;> simp [ha, hb]
  have hsum_par := dvd_add
    (hparity A U_B fun v ↦ ⟨fun hv ↦ (hA_supp v).1 ((hB_one_iff v).mpr hv),
      fun hv ↦ (hA_supp v).2 fun h1 ↦ ((hB_one_iff v).mp h1) hv⟩)
    (hparity C U_D fun v ↦ ⟨fun hv ↦ (hC_supp v).1 ((hD_one_iff v).mpr hv),
      fun hv ↦ (hC_supp v).2 fun h1 ↦ ((hD_one_iff v).mp h1) hv⟩)
  have hauto_g := hauto g; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg0] at hauto_g
  rw [show (∑ v, A v * A (v - g)) - _ + ((∑ v, C v * C (v - g)) - _) =
      ((∑ v, A v * A (v - g)) + (∑ v, C v * C (v - g))) -
        ((#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∉ U_B ∧ v - g ∉ U_B) : ℤ) +
          (#((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ v ∉ U_D ∧ v - g ∉ U_D) : ℤ)) by ring,
    hauto_g, zero_sub, dvd_neg, hcard_compl U_B, hcard_compl U_D, hUB_inter, hUD_inter] at hsum_par
  rcases even_card_offdiag (S_B.erase dB1) with ⟨r₁, hr₁⟩
  rcases even_card_offdiag S_D with ⟨r₂, hr₂⟩
  rcases hp_odd with ⟨m, hm⟩
  have h2p : (p : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  rw [hr₁, hr₂] at hsum_par; push_cast at hsum_par; rw [h2p] at hsum_par
  obtain ⟨t, ht⟩ := hsum_par; omega

end Case2And3a

/-! ### Section 4: Subcase 3b — Affine Reduction to the Case-(B) Parabolic Obstruction -/

section Subcase3b

/-- Obstruction for the `(p - 1)`-line parabolic branch of the coupled `(B, D', A, C)`
autocorrelation system on `(ZMod p) × (ZMod p)` (`p ≥ 5` prime), reduced to
`Finset.not_exists_caseB_parabola_autocorr`. -/
theorem false_of_parabolic_line_family {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (B D' A C : ZMod p × ZMod p → ℤ)
    (hB_rng : ∀ v, 0 ≤ B v ∧ B v ≤ 2)
    (hA_supp : ∀ v, (B v = 1 → A v = 1 ∨ A v = -1) ∧ (B v ≠ 1 → A v = 0))
    (hC_supp : ∀ v, (D' v = 1 → C v = 1 ∨ C v = -1) ∧ (D' v ≠ 1 → C v = 0))
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0)
    (S_B : Finset (Option (ZMod p))) (d₁ d₂ : Option (ZMod p)) (hd₁₂ : d₁ ≠ d₂)
    (hSB_eq : S_B = (univ.erase d₁).erase d₂) (c : Option (ZMod p) → ZMod p)
    (hB_eq : ∀ v, B v = #(S_B.filter fun d ↦ projDir d v = c d))
    (hD_eq : ∀ v, D' v = 1 + (if projDir d₁ v = c d₁ then 1 else 0) -
      (if projDir d₂ v = c d₂ then 1 else 0)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let Ψ := dirPairEquiv hp hd₁₂
  let v₀ : ZMod p × ZMod p := Ψ.symm (c d₁, c d₂)
  let Φ : ZMod p × ZMod p → ZMod p × ZMod p := fun pt ↦ Ψ.symm pt + v₀
  have hproj1 : ∀ pt : ZMod p × ZMod p, projDir d₁ (Φ pt) = pt.1 + c d₁ := fun pt ↦ by
    dsimp only [Φ, v₀]; rw [projDir_add]
    exact congrArg₂ (· + ·) (congrArg Prod.fst (Ψ.apply_symm_apply pt))
      (congrArg Prod.fst (Ψ.apply_symm_apply (c d₁, c d₂)))
  have hproj2 : ∀ pt : ZMod p × ZMod p, projDir d₂ (Φ pt) = pt.2 + c d₂ := fun pt ↦ by
    dsimp only [Φ, v₀]; rw [projDir_add]
    exact congrArg₂ (· + ·) (congrArg Prod.snd (Ψ.apply_symm_apply pt))
      (congrArg Prod.snd (Ψ.apply_symm_apply (c d₁, c d₂)))
  let rOf : Option (ZMod p) → ZMod p := fun d ↦ projDir d (Ψ.symm (1, 0))
  let sOf : Option (ZMod p) → ZMod p := fun d ↦ projDir d (Ψ.symm (0, 1))
  have hΨ_lin : ∀ (d : Option (ZMod p)) (pt : ZMod p × ZMod p),
      projDir d (Ψ.symm pt) = rOf d * pt.1 + sOf d * pt.2 := fun d ⟨x, y⟩ ↦ by
    have hdecomp : Ψ.symm (x, y) =
        (x * (Ψ.symm (1, 0)).1, x * (Ψ.symm (1, 0)).2) +
        (y * (Ψ.symm (0, 1)).1, y * (Ψ.symm (0, 1)).2) := Ψ.injective (by
      rw [Ψ.apply_symm_apply, map_add]
      have h10 := Ψ.apply_symm_apply ((1, 0) : ZMod p × ZMod p)
      have h01 := Ψ.apply_symm_apply ((0, 1) : ZMod p × ZMod p)
      change (x, y) = (projDir d₁ (x * (Ψ.symm (1, 0)).1, x * (Ψ.symm (1, 0)).2),
          projDir d₂ (x * (Ψ.symm (1, 0)).1, x * (Ψ.symm (1, 0)).2)) +
        (projDir d₁ (y * (Ψ.symm (0, 1)).1, y * (Ψ.symm (0, 1)).2),
          projDir d₂ (y * (Ψ.symm (0, 1)).1, y * (Ψ.symm (0, 1)).2))
      simp only [projDir_smul, Prod.mk_add_mk]
      have h10a : projDir d₁ (Ψ.symm (1, 0)) = 1 := congrArg Prod.fst h10
      have h10b : projDir d₂ (Ψ.symm (1, 0)) = 0 := congrArg Prod.snd h10
      have h01a : projDir d₁ (Ψ.symm (0, 1)) = 0 := congrArg Prod.fst h01
      have h01b : projDir d₂ (Ψ.symm (0, 1)) = 1 := congrArg Prod.snd h01
      rw [h10a, h10b, h01a, h01b]; ext <;> ring)
    rw [hdecomp, projDir_add, projDir_smul, projDir_smul]; dsimp only [rOf, sOf]; ring
  have hr_ne : ∀ d ∈ S_B, rOf d ≠ 0 := fun d hd h0 ↦ by
    have hv : Ψ.symm (1, 0) ≠ 0 := fun h ↦ one_ne_zero (by
      have := congrArg (fun u ↦ (Ψ u).1) h; rwa [Ψ.apply_symm_apply, map_zero] at this)
    exact (mem_erase.mp (hSB_eq ▸ hd)).1
      (projDir_eq_zero_imp_eq hp hv h0 (congrArg Prod.snd (Ψ.apply_symm_apply (1, 0))))
  have hs_ne : ∀ d ∈ S_B, sOf d ≠ 0 := fun d hd h0 ↦ by
    have hv : Ψ.symm (0, 1) ≠ 0 := fun h ↦ one_ne_zero (by
      have := congrArg (fun u ↦ (Ψ u).2) h; rwa [Ψ.apply_symm_apply, map_zero] at this)
    exact (mem_erase.mp (mem_erase.mp (hSB_eq ▸ hd)).2).1
      (projDir_eq_zero_imp_eq hp hv h0 (congrArg Prod.fst (Ψ.apply_symm_apply (0, 1))))
  let slopeOf : {d // d ∈ S_B} → (ZMod p)ˣ := fun ⟨d, hd⟩ ↦
    Units.mk0 (-(rOf d * (sOf d)⁻¹))
      (neg_ne_zero.mpr (mul_ne_zero (hr_ne d hd) (inv_ne_zero (hs_ne d hd))))
  have hslope_inj : Function.Injective slopeOf := fun ⟨d, hd⟩ ⟨d', hd'⟩ heq ↦ by
    have hval : -(rOf d * (sOf d)⁻¹) = -(rOf d' * (sOf d')⁻¹) := congrArg Units.val heq
    let w : ZMod p × ZMod p := Ψ.symm (1, -(rOf d * (sOf d)⁻¹))
    have hw : w ≠ 0 := fun h ↦ one_ne_zero (by
      have := congrArg (fun u ↦ (Ψ u).1) h; rwa [Ψ.apply_symm_apply, map_zero] at this)
    have hd0 : projDir d w = 0 := by
      dsimp only [w]; rw [hΨ_lin, mul_one]; linear_combination -rOf d * mul_inv_cancel₀ (hs_ne d hd)
    have hd'0 : projDir d' w = 0 := by
      dsimp only [w]; rw [hΨ_lin, mul_one, hval]
      linear_combination -rOf d' * mul_inv_cancel₀ (hs_ne d' hd')
    exact Subtype.ext (projDir_eq_zero_imp_eq hp hw hd0 hd'0)
  have hcard_SB : Fintype.card {d // d ∈ S_B} = Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_coe, ZMod.card_units_eq_totient, Nat.totient_prime hp, hSB_eq,
      card_erase_of_mem (mem_erase.mpr ⟨hd₁₂.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_option, ZMod.card]; omega
  let e : {d // d ∈ S_B} ≃ (ZMod p)ˣ := Equiv.ofBijective slopeOf
    ((Fintype.bijective_iff_injective_and_card slopeOf).mpr ⟨hslope_inj, hcard_SB⟩)
  let b' : (ZMod p)ˣ → ZMod p := fun m ↦
    (sOf (e.symm m).val)⁻¹ * (c (e.symm m).val - projDir (e.symm m).val v₀)
  have hline_count : ∀ pt : ZMod p × ZMod p,
      #((univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦ pt.2 = (m : ZMod p) * pt.1 + b' m) =
        #(S_B.filter fun d ↦ projDir d (Φ pt) = c d) := fun ⟨x, y⟩ ↦ by
    refine Finset.card_bij (fun m _ ↦ (e.symm m).val) ?_
      (fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h)) ?_
    · intro m hm; have heq : y = (m : ZMod p) * x + b' m := (mem_filter.mp hm).2
      let d := (e.symm m).val; have hd : d ∈ S_B := (e.symm m).property
      have hm_val : (m : ZMod p) = -(rOf d * (sOf d)⁻¹) :=
        congrArg Units.val (e.apply_symm_apply m).symm
      refine mem_filter.mpr ⟨hd, ?_⟩
      dsimp only [Φ]; rw [projDir_add, hΨ_lin]; dsimp only [b'] at heq; rw [hm_val] at heq
      have hmul : sOf d * y = sOf d * (-(rOf d * (sOf d)⁻¹) * x +
          (sOf d)⁻¹ * (c d - projDir d v₀)) := congrArg (fun z ↦ sOf d * z) heq
      linear_combination hmul - (rOf d * x - (c d - projDir d v₀)) * mul_inv_cancel₀ (hs_ne d hd)
    · intro d hd; let m : (ZMod p)ˣ := e ⟨d, (mem_filter.mp hd).1⟩
      have hm_symm : e.symm m = ⟨d, (mem_filter.mp hd).1⟩ := e.symm_apply_apply _
      refine ⟨m, mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val hm_symm⟩
      have hproj : projDir d (Φ (x, y)) = c d := (mem_filter.mp hd).2
      dsimp only [Φ] at hproj; rw [projDir_add, hΨ_lin] at hproj
      have h1 : sOf d * y = -rOf d * x + (c d - projDir d v₀) := by linear_combination hproj
      have h2 := congrArg (fun z ↦ (sOf d)⁻¹ * z) h1
      have hm_val : (m : ZMod p) = -(rOf d * (sOf d)⁻¹) := rfl
      simp only [b', hm_symm]; rw [hm_val]
      linear_combination h2 - y * inv_mul_cancel₀ (hs_ne d (mem_filter.mp hd).1)
  have hno3 : ∀ pt : ZMod p × ZMod p,
      #((univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦ pt.2 = (m : ZMod p) * pt.1 + b' m) ≤
        2 := fun pt ↦ by rw [hline_count pt]; have := hB_eq (Φ pt); have := (hB_rng (Φ pt)).2; omega
  have hD_supp_iff : ∀ pt : ZMod p × ZMod p,
      ((pt.1 ≠ 0 ∧ pt.2 ≠ 0) ∨ pt = (0, 0)) ↔ D' (Φ pt) = 1 := fun ⟨x, y⟩ ↦ by
    rw [hD_eq, hproj1, hproj2]; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  have hB_one_iff : ∀ pt : ZMod p × ZMod p,
      #((univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦ pt.2 = (m : ZMod p) * pt.1 + b' m) =
        1 ↔ B (Φ pt) = 1 := fun pt ↦ by rw [hline_count pt, hB_eq (Φ pt)]; omega
  exact not_exists_caseB_parabola_autocorr hp hp5 b' hno3
    (Configuration.exists_parabola_of_no_three_concurrent_lines_units hp hp5 b' hno3)
    (fun pt ↦ C (Φ pt)) (fun pt ↦ A (Φ pt))
    (fun pt ↦ ⟨fun h ↦ (hC_supp (Φ pt)).1 ((hD_supp_iff pt).mp h),
      fun h ↦ (hC_supp (Φ pt)).2 fun h1 ↦ h ((hD_supp_iff pt).mpr h1)⟩)
    (fun pt ↦ ⟨fun h ↦ (hA_supp (Φ pt)).1 ((hB_one_iff pt).mp h),
      fun h ↦ (hA_supp (Φ pt)).2 fun h1 ↦ h ((hB_one_iff pt).mpr h1)⟩)
    (fun g ↦ by rw [add_comm]; exact autocorr_affine_equiv Ψ.symm v₀ A C hauto g)

end Subcase3b

end Finset.CyclicFourObstruction
