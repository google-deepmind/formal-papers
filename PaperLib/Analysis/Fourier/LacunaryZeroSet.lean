/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HadamardLacunary
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Zygmund's $\Lambda(4)$ Inequality, Tail Observability, and Lacunary Zero Sets

A sequence of positive integers $(n_j)_{j \ge 0}$ is *Hadamard lacunary* with gap ratio $q > 1$ if
$n_0 \ge 1$ and $n_{j + 1} \ge q\,n_j$ for every $j \in \mathbb{N}$. Exponential growth restricts
additive coincidences among signed frequencies $\pm n_j$: every nonzero integer $\nu \ne 0$ admits
at most $R(q)$ representations $\nu = u - v$ with $u, v$ in the nonzero lacunary spectrum, and any
nonzero difference in the $m$-tail $\{\pm n_{j + m} : j \ge 0\}$ has magnitude at least
$\min(2, q - 1)\,n_m$.

This module develops the classical analytic consequences of Hadamard lacunarity on the additive
circle `AddCircle T` ($T > 0$) under standard Lean axioms:

1. **Difference-multiplicity bound and Zygmund's $\Lambda(4)$ estimate**: every $f \in L^2$ on
   `AddCircle T` whose Fourier coefficients vanish outside `lacunarySpectrum n` belongs to $L^4$
   and satisfies $\int \|f\|^4 \le C_q \bigl(\int \|f\|^2\bigr)^2$.
2. **Uniform tail $L^2$ observability**: for every measurable $E \subseteq \mathrm{AddCircle}(T)$
   of positive Haar measure, high-frequency lacunary tails satisfy a uniform lower $L^2$ energy
   bound on all measurable subsets $E' \subseteq E$ with $\mu(E \setminus E') \le \eta$.
3. **Zygmund's positive-measure zero-set theorem**: if $f \in L^2(\mathrm{AddCircle}(T))$ has
   Fourier spectrum in `lacunarySpectrum n` and vanishes almost everywhere on a measurable set of
   positive Haar measure, then $f = 0$.
4. **Level-set corollary and sharpness**: every level set on `AddCircle T` of a nonconstant $L^2$
   function supported on `lacunarySpectrum n` has Haar measure zero, whereas non-lacunary $L^2$
   step functions can vanish on subsets of positive Haar measure without vanishing identically.

## Main declarations

* `AddCircle.memLp_four_of_isHadamardLacunary`,
  `AddCircle.integral_pow_four_le_of_isHadamardLacunary`: Zygmund's $\Lambda(4)$ embedding and
  fourth-moment inequality on `AddCircle T`.
* `AddCircle.exists_tail_L2_observability_of_isHadamardLacunary`: uniform $L^2$ observability for
  high-frequency lacunary tails across measurable subsets $E' \subseteq E$ of small measure deficit.
* `AddCircle.eq_zero_of_isHadamardLacunary_of_ae_eq_zero_on_pos`,
  `AddCircle.fourierCoeff_eq_zero_of_isHadamardLacunary_of_ae_eq_zero_on_pos`,
  `AddCircle.haarAddCircle_levelSet_eq_zero_of_isHadamardLacunary`: Zygmund's positive-measure
  uniqueness theorem and $L^2$ level-set corollary.
* `AddCircle.exists_Lp_ne_zero_ae_eq_zero_on_pos_haarAddCircle`: non-lacunary sharpness witness on
  `AddCircle T`.

## References

* Gaétan Leclerc, Mostafa Sabri, Tuomas Sahlsten, *Arbitrarily Fast Quantum Dispersion in
  Long-Range Crystals*, arXiv:2608.27326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal Real Topology

namespace AddCircle

private theorem card_filter_sub_eq_le_add_two_of_subset_lacunarySpectrum {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (F : Finset ℤ)
    (hF : (F : Set ℤ) ⊆ lacunarySpectrum n) {ν : ℤ} (hν : ν ≠ 0) :
    ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card ≤ hadamardDiffMultBound q + 2 := by
  let F₀ := F.erase 0
  have hF₀ : (F₀ : Set ℤ) ⊆ lacunarySpectrum n := fun k hk ↦ hF (Finset.mem_of_mem_erase hk)
  have hsub : (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν) ⊆
      insert (0, -ν) (insert (ν, 0) ((F₀ ×ˢ F₀).filter (fun p ↦ p.1 - p.2 = ν))) := by
    rintro ⟨u, v⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, huv⟩
    rcases Finset.mem_product.mp hpF with ⟨huF, hvF⟩
    simp only at huv
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    by_cases hu0 : u = 0
    · exact Or.inl ⟨hu0, by omega⟩
    · by_cases hv0 : v = 0
      · exact Or.inr (Or.inl ⟨by omega, hv0⟩)
      · exact Or.inr (Or.inr ⟨⟨Finset.mem_erase.mpr ⟨hu0, huF⟩,
          Finset.mem_erase.mpr ⟨hv0, hvF⟩⟩, huv⟩)
  calc
    ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card
      ≤ (insert (0, -ν) (insert (ν, 0) ((F₀ ×ˢ F₀).filter (fun p ↦ p.1 - p.2 = ν)))).card :=
        Finset.card_le_card hsub
    _ ≤ ((F₀ ×ˢ F₀).filter (fun p ↦ p.1 - p.2 = ν)).card + 2 := by
        exact (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_insert_le _ _))
    _ ≤ hadamardDiffMultBound q + 2 :=
        Nat.add_le_add_right
          (card_filter_sub_eq_le_of_subset_lacunarySpectrum hn F₀ hF₀
            (Finset.notMem_erase 0 F) hν) 2


/-! ### Finite Trigonometric Polynomial Algebra, $\Lambda(4)$ Estimate, and Tail Observability -/

section LambdaFourAndObservability

variable {T : ℝ} [hT : Fact (0 < T)]

private def diffCoeff (F : Finset ℤ) (c : ℤ → ℂ) (ν : ℤ) : ℂ :=
  ∑ p ∈ (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν), c p.1 * conj (c p.2)

private theorem coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ 2 (haarAddCircle (T := T))) :
    ((∑ i ∈ s, g i : Lp ℂ 2 (haarAddCircle (T := T))) : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℂ 2 (haarAddCircle (T := T))).mono fun x hx ↦ by
        rw [hx]
        simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]

omit hT in
private theorem norm_sq_trigPoly_eq_sum_diffCoeff (F : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle T) :
    ((‖∑ u ∈ F, c u * fourier u x‖ ^ 2 : ℝ) : ℂ) =
      ∑ ν ∈ (F ×ˢ F).image (fun p ↦ p.1 - p.2), diffCoeff F c ν * fourier ν x := by
  let D := (F ×ˢ F).image (fun p ↦ p.1 - p.2)
  have hpart : (F ×ˢ F) = D.biUnion (fun ν ↦ (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)) := by
    ext p
    simp only [D, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨p.1 - p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj : (D : Set ℤ).PairwiseDisjoint
      (fun ν ↦ (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)) := by
    intro ν₁ _ ν₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2]
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ p ∈ F ×ˢ F,
      c p.1 * fourier p.1 x * conj (c p.2 * fourier p.2 x) =
        (c p.1 * conj (c p.2)) * fourier (p.1 - p.2) x := by
    intro p _
    rw [map_mul, ← fourier_neg, show p.1 - p.2 = p.1 + -p.2 by ring, fourier_add]
    ring
  rw [Finset.sum_congr (s₁ := F ×ˢ F) rfl hterm]
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [diffCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [(Finset.mem_filter.mp hp).2]

private theorem diffCoeff_zero (F : Finset ℤ) (c : ℤ → ℂ) :
    diffCoeff F c 0 = ((∑ u ∈ F, ‖c u‖ ^ 2 : ℝ) : ℂ) := by
  have hdiag : (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = 0) = F.image (fun u ↦ (u, u)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, sub_eq_zero, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
    · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
  rw [diffCoeff, hdiag, Finset.sum_image (fun u _ v _ h ↦ (Prod.mk.inj h).1)]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Complex.mul_conj' (c u)

private theorem sum_norm_diffCoeff_sq_le (F : Finset ℤ) (c : ℤ → ℂ) {M : ℕ}
    (hM : ∀ ν : ℤ, ν ≠ 0 → ((F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)).card ≤ M) :
    ∑ ν ∈ ((F ×ˢ F).image (fun p ↦ p.1 - p.2)).erase 0, ‖diffCoeff F c ν‖ ^ 2 ≤
      (M : ℝ) * (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 := by
  let D₀ := ((F ×ˢ F).image (fun p ↦ p.1 - p.2)).erase 0
  let fiber : ℤ → Finset (ℤ × ℤ) := fun ν ↦ (F ×ˢ F).filter (fun p ↦ p.1 - p.2 = ν)
  have heach : ∀ ν ∈ D₀, ‖diffCoeff F c ν‖ ^ 2 ≤
      (M : ℝ) * ∑ p ∈ fiber ν, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
    intro ν hν
    have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hν).1
    have h1 : ‖diffCoeff F c ν‖ ≤ ∑ p ∈ fiber ν, (1 : ℝ) * (‖c p.1‖ * ‖c p.2‖) := by
      calc
        ‖diffCoeff F c ν‖ ≤ ∑ p ∈ fiber ν, ‖c p.1 * conj (c p.2)‖ := norm_sum_le _ _
        _ = ∑ p ∈ fiber ν, (1 : ℝ) * (‖c p.1‖ * ‖c p.2‖) := by simp
    have h2 : ‖diffCoeff F c ν‖ ^ 2 ≤ (∑ p ∈ fiber ν, (1 : ℝ) * (‖c p.1‖ * ‖c p.2‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fiber ν) (fun _ ↦ (1 : ℝ))
      (fun p ↦ ‖c p.1‖ * ‖c p.2‖)
    have hcard : (∑ _p ∈ fiber ν, (1 : ℝ) ^ 2) ≤ (M : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (hM ν hν0)
    have hprod : ∑ p ∈ fiber ν, (‖c p.1‖ * ‖c p.2‖) ^ 2 =
        ∑ p ∈ fiber ν, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ mul_pow _ _ 2
    rw [hprod] at hcs
    exact h2.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  have hdisj : (D₀ : Set ℤ).PairwiseDisjoint fiber := by
    intro ν₁ _ ν₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2]
  have hsub : D₀.biUnion fiber ⊆ F ×ˢ F := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨ν, _, hpν⟩
    exact (Finset.mem_filter.mp hpν).1
  calc
    ∑ ν ∈ D₀, ‖diffCoeff F c ν‖ ^ 2
      ≤ ∑ ν ∈ D₀, (M : ℝ) * ∑ p ∈ fiber ν, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 :=
        Finset.sum_le_sum heach
    _ = (M : ℝ) * ∑ p ∈ D₀.biUnion fiber, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
    _ ≤ (M : ℝ) * ∑ p ∈ F ×ˢ F, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (Nat.cast_nonneg M)
    _ = (M : ℝ) * (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 := by
        rw [Finset.sum_product (f := fun p : ℤ × ℤ ↦ ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2)]
        dsimp only
        rw [← Finset.sum_mul_sum, sq]

private theorem coeFn_finset_sum_smul_fourierLp (A : Finset ℤ) (b : ℤ → ℂ) :
    ((∑ k ∈ A, b k • fourierLp (T := T) 2 k : Lp ℂ 2 (haarAddCircle (T := T))) :
        AddCircle T → ℂ) =ᵐ[haarAddCircle] fun x ↦ ∑ k ∈ A, b k * fourier k x := by
  have hsum := coeFn_finset_sum_lp (T := T) A (fun k ↦ b k • fourierLp (T := T) 2 k)
  have hterm : ∀ k ∈ A, ((b k • fourierLp (T := T) 2 k : Lp ℂ 2 haarAddCircle) :
      AddCircle T → ℂ) =ᵐ[haarAddCircle] fun x ↦ b k * fourier k x := by
    intro k _
    filter_upwards [Lp.coeFn_smul (b k) (fourierLp (T := T) 2 k),
      coeFn_fourierLp (T := T) 2 k] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  filter_upwards [hsum, (Filter.eventually_all_finset A).mpr hterm] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl fun k hk ↦ hx2 k hk

private theorem fourierCoeff_sub_lp (f g : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [← fourierBasis_repr, map_sub, FunLike.coe_sub, Pi.sub_apply,
    fourierBasis_repr, fourierBasis_repr]

private theorem fourierCoeff_smul_lp (c : ℂ) (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (c • f) k = c * fourierCoeff f k := by
  rw [← fourierBasis_repr, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr]

private theorem fourierCoeff_finset_sum_lp {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff ((∑ i ∈ s, g i : Lp ℂ 2 (haarAddCircle (T := T))) : AddCircle T → ℂ) k =
      ∑ i ∈ s, fourierCoeff (g i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, ← fourierBasis_repr, map_zero, FunLike.coe_zero, Pi.zero_apply,
        Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← fourierBasis_repr, map_add, FunLike.coe_add, Pi.add_apply,
        fourierBasis_repr, fourierBasis_repr, ih, Finset.sum_insert ha]

private theorem fourierCoeff_fourierLp_eq (k i : ℤ) :
    fourierCoeff (fourierLp (T := T) 2 k) i = if k = i then 1 else 0 := by
  classical
  rw [← fourierBasis_repr, ← coe_fourierBasis, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_apply]
  simp [eq_comm]

private theorem integral_norm_sq_sum_fourier (A : Finset ℤ) (b : ℤ → ℂ) :
    ∫ x : AddCircle T, ‖∑ k ∈ A, b k * fourier k x‖ ^ 2 ∂haarAddCircle =
      ∑ k ∈ A, ‖b k‖ ^ 2 := by
  classical
  let g : Lp ℂ 2 (haarAddCircle (T := T)) := ∑ k ∈ A, b k • fourierLp (T := T) 2 k
  have hae := coeFn_finset_sum_smul_fourierLp (T := T) A b
  have hcoeff : ∀ i : ℤ, fourierCoeff g i = if i ∈ A then b i else 0 := by
    intro i
    dsimp only [g]
    rw [fourierCoeff_finset_sum_lp (T := T) A]
    simp_rw [fourierCoeff_smul_lp, fourierCoeff_fourierLp_eq]
    simp [Finset.sum_ite_eq']
  have hparseval := tsum_sq_fourierCoeff g
  have hint : ∫ x : AddCircle T, ‖g x‖ ^ 2 ∂haarAddCircle =
      ∫ x : AddCircle T, ‖∑ k ∈ A, b k * fourier k x‖ ^ 2 ∂haarAddCircle :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← hint, ← hparseval]
  simp_rw [hcoeff]
  rw [tsum_eq_sum (s := A)]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  · intro i hi
    simp [hi]

private theorem integral_pow_four_trigPoly_le {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    (F : Finset ℤ) (hF : (F : Set ℤ) ⊆ lacunarySpectrum n) (c : ℤ → ℂ) :
    ∫ x : AddCircle T, ‖∑ u ∈ F, c u * fourier u x‖ ^ 4 ∂haarAddCircle ≤
      ((hadamardDiffMultBound q + 3 : ℕ) : ℝ) * (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 := by
  let D := (F ×ˢ F).image (fun p ↦ p.1 - p.2)
  have hpt : ∀ x : AddCircle T,
      ‖∑ u ∈ F, c u * fourier u x‖ ^ 4 =
        ‖∑ ν ∈ D, diffCoeff F c ν * fourier ν x‖ ^ 2 := by
    intro x
    have h := congrArg norm (norm_sq_trigPoly_eq_sum_diffCoeff (T := T) F c x)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
    calc
      ‖∑ u ∈ F, c u * fourier u x‖ ^ 4 = (‖∑ u ∈ F, c u * fourier u x‖ ^ 2) ^ 2 := by ring
      _ = ‖∑ ν ∈ D, diffCoeff F c ν * fourier ν x‖ ^ 2 := by rw [h]
  simp_rw [hpt]
  rw [integral_norm_sq_sum_fourier]
  have hoff := sum_norm_diffCoeff_sq_le F c
    (fun ν hν ↦ card_filter_sub_eq_le_add_two_of_subset_lacunarySpectrum hn F hF hν)
  have hsplit : ∑ ν ∈ D, ‖diffCoeff F c ν‖ ^ 2 ≤
      ‖diffCoeff F c 0‖ ^ 2 + ∑ ν ∈ D.erase 0, ‖diffCoeff F c ν‖ ^ 2 := by
    by_cases h0 : (0 : ℤ) ∈ D
    · rw [← Finset.add_sum_erase D _ h0]
    · rw [Finset.erase_eq_of_notMem h0]
      linarith [sq_nonneg ‖diffCoeff F c 0‖]
  have hd0 : ‖diffCoeff F c 0‖ ^ 2 = (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 := by
    rw [diffCoeff_zero, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    ∑ ν ∈ D, ‖diffCoeff F c ν‖ ^ 2
      ≤ (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 +
          ((hadamardDiffMultBound q + 2 : ℕ) : ℝ) * (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 := by
        linarith [hsplit, hd0, hoff]
    _ = ((hadamardDiffMultBound q + 3 : ℕ) : ℝ) * (∑ u ∈ F, ‖c u‖ ^ 2) ^ 2 := by
        push_cast; ring

/-- Zygmund's $\Lambda(4)$ embedding: every $f \in L^2(\mathrm{AddCircle}(T))$ whose Fourier
coefficients vanish outside a Hadamard lacunary spectrum `lacunarySpectrum n` belongs to $L^4$
and satisfies `eLpNorm f 4 haarAddCircle ^ 4 ≤ (hadamardDiffMultBound q + 3) * ‖f‖ ^ 4`. -/
private theorem memLp_four_and_eLpNorm_le_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hf : ∀ k ∉ lacunarySpectrum n, fourierCoeff f k = 0) :
    MemLp f 4 (haarAddCircle (T := T)) ∧
      eLpNorm f 4 (haarAddCircle (T := T)) ≤
        ENNReal.ofReal (((hadamardDiffMultBound q + 3 : ℕ) : ℝ) *
          (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) ^ 2) ^ ((1 : ℝ) / 4) := by
  classical
  let K : ℝ := ((hadamardDiffMultBound q + 3 : ℕ) : ℝ) *
    (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) ^ 2
  let C : ℝ≥0∞ := ENNReal.ofReal K ^ ((1 : ℝ) / 4)
  let sSet : ℕ → Finset ℤ := fun M ↦
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ∈ lacunarySpectrum n)
  let gLp : ℕ → Lp ℂ 2 (haarAddCircle (T := T)) := fun M ↦
    ∑ u ∈ sSet M, fourierCoeff f u • fourierLp (T := T) 2 u
  have htend_L2 : Tendsto gLp atTop (𝓝 f) := by
    -- Use Finset exhaustion along `atTop : Filter (Finset ℤ)` via `Icc (-M) M`:
    have hexh : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup Int.natAbs, fun M hM k hk ↦ Finset.mem_Icc.mpr ?_⟩
      have hle : k.natAbs ≤ M := (Finset.le_sup hk).trans hM
      omega
    have hcomp := (hasSum_fourier_series_L2 f).comp hexh
    refine hcomp.congr fun M ↦ ?_
    dsimp only [Function.comp_def, gLp, sSet]
    symm
    refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
    by_contra hk
    exact hne (by simp [hf k hk])
  obtain ⟨ns, _, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp htend_L2).exists_seq_tendsto_ae
  have hbound : ∀ i : ℕ, eLpNorm (gLp (ns i)) 4 (haarAddCircle (T := T)) ≤ C := by
    intro i
    let F := sSet (ns i)
    let P : AddCircle T → ℂ := fun x ↦ ∑ u ∈ F, fourierCoeff f u * fourier u x
    have hP_cont : Continuous P :=
      continuous_finsetSum F fun u _ ↦ continuous_const.mul (fourier u).continuous
    have hP_memLp : MemLp P 4 (haarAddCircle (T := T)) :=
      hP_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae_gP : (gLp (ns i) : AddCircle T → ℂ) =ᵐ[haarAddCircle] P :=
      coeFn_finset_sum_smul_fourierLp (T := T) F (fourierCoeff f)
    have hF_sub : (F : Set ℤ) ⊆ lacunarySpectrum n := fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hsum_le : ∑ u ∈ F, ‖fourierCoeff f u‖ ^ 2 ≤
        ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
      rw [← tsum_sq_fourierCoeff f]
      exact (hasSum_sq_fourierCoeff f).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
    have hint_le : ∫ x : AddCircle T, ‖P x‖ ^ 4 ∂haarAddCircle ≤ K := by
      calc
        ∫ x : AddCircle T, ‖P x‖ ^ 4 ∂haarAddCircle
          ≤ ((hadamardDiffMultBound q + 3 : ℕ) : ℝ) * (∑ u ∈ F, ‖fourierCoeff f u‖ ^ 2) ^ 2 :=
            integral_pow_four_trigPoly_le hn F hF_sub (fourierCoeff f)
        _ ≤ K := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le 2)
              (Nat.cast_nonneg _)
    rw [eLpNorm_congr_ae hae_gP]
    have heq := hP_memLp.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at heq
    have h4 : eLpNorm P 4 (haarAddCircle (T := T)) ^ (4 : ℝ) ≤ ENNReal.ofReal K := by
      rw [heq, Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hint_le
    calc
      eLpNorm P 4 (haarAddCircle (T := T))
        = (eLpNorm P 4 (haarAddCircle (T := T)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← ENNReal.rpow_mul, show (4 : ℝ) * ((1 : ℝ) / 4) = 1 by ring, ENNReal.rpow_one]
      _ ≤ C := ENNReal.rpow_le_rpow h4 (by positivity)
  have heLp_le : eLpNorm f 4 (haarAddCircle (T := T)) ≤ C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
      (fun i ↦ Lp.aestronglyMeasurable (gLp (ns i))) (Lp.aestronglyMeasurable f) hae_sub
  have hC_lt : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_lt_top.ne
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (heLp_le.trans_lt hC_lt), heLp_le⟩

/-- Zygmund's $\Lambda(4)$ regularity theorem: every $L^2$ function on `AddCircle T` supported in a
Hadamard lacunary spectrum belongs to $L^4$. -/
theorem memLp_four_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ} (hn : IsHadamardLacunary q n)
    (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hf : ∀ k ∉ lacunarySpectrum n, fourierCoeff f k = 0) :
    MemLp f 4 (haarAddCircle (T := T)) :=
  (memLp_four_and_eLpNorm_le_of_isHadamardLacunary hn f hf).1

/-- Zygmund's $\Lambda(4)$ fourth-moment inequality: for every $f \in L^2(\mathrm{AddCircle}(T))$
whose Fourier coefficients vanish outside `lacunarySpectrum n`,
$\int \|f\|^4 \le (R(q) + 3)\bigl(\int \|f\|^2\bigr)^2$. -/
theorem integral_pow_four_le_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hf : ∀ k ∉ lacunarySpectrum n, fourierCoeff f k = 0) :
    ∫ x : AddCircle T, ‖f x‖ ^ 4 ∂haarAddCircle ≤
      ((hadamardDiffMultBound q + 3 : ℕ) : ℝ) *
        (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) ^ 2 := by
  obtain ⟨hmem, hle⟩ := memLp_four_and_eLpNorm_le_of_isHadamardLacunary hn f hf
  let K : ℝ := ((hadamardDiffMultBound q + 3 : ℕ) : ℝ) *
    (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hpow := ENNReal.rpow_le_rpow hle (show (0 : ℝ) ≤ 4 by positivity)
  rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 4) * 4 = 1 by ring, ENNReal.rpow_one] at hpow
  have heq := hmem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at heq
  rw [heq, Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ by positivity)] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff hK_nn).mp hpow

/-! ### Uniform Tail $L^2$ Observability -/

/-- Uniform tail $L^2$ observability on measurable sets of positive Haar measure: given
`IsHadamardLacunary q n` and measurable `E ⊆ AddCircle T` with `0 < haarAddCircle E`, there exist a
tail index `m₀ : ℕ` and measure-deficit threshold `η > 0` such that for every measurable `E' ⊆ E`
with `(haarAddCircle (E \ E')).toReal ≤ η` and every `g ∈ L^2` supported on
`lacunaryTailSpectrum n m₀`, at least `(haarAddCircle E).toReal / 4` of the global $L^2$ energy of
`g` concentrates on `E'`. -/
theorem exists_tail_L2_observability_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) {E : Set (AddCircle T)} (hE : MeasurableSet E)
    (hE_pos : 0 < haarAddCircle E) :
    ∃ (m₀ : ℕ) (η : ℝ), 0 < η ∧
      ∀ {E' : Set (AddCircle T)}, MeasurableSet E' → E' ⊆ E →
        (haarAddCircle (E \ E')).toReal ≤ η →
        ∀ g : Lp ℂ 2 (haarAddCircle (T := T)),
          (∀ k ∉ lacunaryTailSpectrum n m₀, fourierCoeff g k = 0) →
          ((haarAddCircle E).toReal / 4) * ∫ x : AddCircle T, ‖g x‖ ^ 2 ∂haarAddCircle ≤
            ∫ x in E', ‖g x‖ ^ 2 ∂haarAddCircle := by
  classical
  let μE : ℝ := (haarAddCircle E).toReal
  have hμE_pos : 0 < μE := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top _ _)
  let R : ℕ := hadamardDiffMultBound q
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (one_le_hadamardDiffMultBound q)
  let ε : ℝ := μE ^ 2 / (64 * (R : ℝ))
  have hε_pos : 0 < ε := by positivity
  let χE : Lp ℂ 2 (haarAddCircle (T := T)) := indicatorConstLp 2 hE (measure_ne_top _ _) 1
  have hhas_χE := hasSum_sq_fourierCoeff χE
  obtain ⟨B₀, hB₀⟩ := Metric.tendsto_atTop.mp hhas_χE ε hε_pos
  have htail_B₀ : ∀ A : Finset ℤ, Disjoint A B₀ →
      ∑ k ∈ A, ‖fourierCoeff χE k‖ ^ 2 ≤ ε := by
    intro A hdisj
    have hle := hhas_χE.summable.sum_le_tsum (A ∪ B₀) (fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_union hdisj, hhas_χE.tsum_eq] at hle
    have hdist := hB₀ B₀ Finset.Subset.rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let M_B : ℝ := ((B₀.sup Int.natAbs : ℕ) : ℝ) + 1
  have hgap_pos : 0 < min 2 (q - 1) := lt_min (by positivity) (sub_pos.mpr hn.one_lt)
  obtain ⟨m₀, hm₀⟩ := (Filter.tendsto_atTop.mp hn.tendsto_atTop
    (⌈M_B / min 2 (q - 1)⌉₊)).exists
  have hm₀_bound : M_B ≤ min 2 (q - 1) * (n m₀ : ℝ) := by
    have h1 : M_B / min 2 (q - 1) ≤ (n m₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hm₀)
    rwa [div_le_iff₀ hgap_pos, mul_comm] at h1
  let η : ℝ := min (μE / 4) ε
  refine ⟨m₀, η, lt_min (by positivity) hε_pos, ?_⟩
  intro E' hE' hE'_sub hdef g hg_spec
  -- First prove the lower bound on finite trigonometric polynomials supported in the tail.
  have hpoly : ∀ (F : Finset ℤ) (hF : (F : Set ℤ) ⊆ lacunaryTailSpectrum n m₀) (c : ℤ → ℂ),
      (μE / 4) * (∑ u ∈ F, ‖c u‖ ^ 2) ≤
        ∫ x in E', ‖∑ u ∈ F, c u * fourier u x‖ ^ 2 ∂haarAddCircle := by
    intro F hF c
    let P : AddCircle T → ℂ := fun x ↦ ∑ u ∈ F, c u * fourier u x
    let S₂ : ℝ := ∑ u ∈ F, ‖c u‖ ^ 2
    let D := (F ×ˢ F).image (fun p ↦ p.1 - p.2)
    let D₀ := D.erase 0
    let χE' : Lp ℂ 2 (haarAddCircle (T := T)) := indicatorConstLp 2 hE' (measure_ne_top _ _) 1
    let χDiff : Lp ℂ 2 (haarAddCircle (T := T)) :=
      indicatorConstLp 2 (hE.diff hE') (measure_ne_top _ _) 1
    have hfourier_set : ∀ (H : Set (AddCircle T)) (hH : MeasurableSet H) (ν : ℤ),
        ∫ x in H, fourier ν x ∂haarAddCircle =
          fourierCoeff (indicatorConstLp 2 hH (measure_ne_top haarAddCircle H) (1 : ℂ)) (-ν) := by
      intro H hH ν
      rw [fourierCoeff]
      simp only [neg_neg, smul_eq_mul]
      have hae_ind : (indicatorConstLp 2 hH (measure_ne_top haarAddCircle H) (1 : ℂ) :
          AddCircle T → ℂ) =ᵐ[haarAddCircle] H.indicator fun _ ↦ (1 : ℂ) :=
        indicatorConstLp_coeFn
      have hcongr : ∫ x : AddCircle T, fourier ν x *
          indicatorConstLp 2 hH (measure_ne_top haarAddCircle H) (1 : ℂ) x ∂haarAddCircle =
          ∫ x : AddCircle T, H.indicator (fun x ↦ fourier ν x) x ∂haarAddCircle := by
        refine integral_congr_ae (hae_ind.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        by_cases hxH : x ∈ H <;> simp [hxH]
      rw [hcongr, integral_indicator hH]
    have hint_eq : ((∫ x in E', ‖P x‖ ^ 2 ∂haarAddCircle : ℝ) : ℂ) =
        ∑ ν ∈ D, diffCoeff F c ν * fourierCoeff χE' (-ν) := by
      rw [← integral_complex_ofReal]
      dsimp only [P]
      simp_rw [norm_sq_trigPoly_eq_sum_diffCoeff (T := T) F c]
      change ∫ x in E', ∑ ν ∈ D, diffCoeff F c ν * fourier ν x ∂haarAddCircle =
        ∑ ν ∈ D, diffCoeff F c ν * fourierCoeff χE' (-ν)
      rw [integral_finsetSum D (f := fun ν x ↦ diffCoeff F c ν * fourier ν x) fun ν _ ↦
        ((continuous_const.mul (fourier ν).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [integral_const_mul, hfourier_set E' hE' ν]
    have hcoeff_split : ∀ k : ℤ, fourierCoeff χE k = fourierCoeff χE' k + fourierCoeff χDiff k := by
      intro k
      have hdisj : Disjoint E' (E \ E') := disjoint_sdiff_self_right
      have hunion : E' ∪ (E \ E') = E := Set.union_sdiff_cancel hE'_sub
      have hLp_eq : χE = χE' + χDiff := by
        dsimp only [χE, χE', χDiff]
        have h := indicatorConstLp_disjoint_union (p := 2) (μ := haarAddCircle (T := T))
          hE' (hE.diff hE') (measure_ne_top _ _) (measure_ne_top _ _) hdisj (1 : ℂ)
        exact (by simp_rw [hunion] at h; exact h)
      rw [hLp_eq, ← fourierBasis_repr, map_add, FunLike.coe_add, Pi.add_apply,
        fourierBasis_repr, fourierBasis_repr]
    have hmain_E' : fourierCoeff χE' 0 = ((haarAddCircle E').toReal : ℂ) := by
      have := hfourier_set E' hE' 0
      simpa [fourier_zero, Measure.real] using this.symm
    have hsum_D : ∑ ν ∈ D, diffCoeff F c ν * fourierCoeff χE' (-ν) =
        ((haarAddCircle E').toReal * S₂ : ℝ) +
          ∑ ν ∈ D₀, diffCoeff F c ν * fourierCoeff χE' (-ν) := by
      by_cases h0 : (0 : ℤ) ∈ D
      · rw [← Finset.add_sum_erase D _ h0, neg_zero, diffCoeff_zero, hmain_E']
        dsimp only [S₂]
        push_cast; ring
      · have hF_empty : F = ∅ := by
          by_contra hne
          obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hne
          exact h0 (Finset.mem_image.mpr ⟨(u, u), Finset.mem_product.mpr ⟨hu, hu⟩, sub_self u⟩)
        subst hF_empty
        simp [D, D₀, S₂]
    have hoff_re : ‖∑ ν ∈ D₀, diffCoeff F c ν * fourierCoeff χE' (-ν)‖ ≤ (μE / 4) * S₂ := by
      have hd_sq : ∑ ν ∈ D₀, ‖diffCoeff F c ν‖ ^ 2 ≤ (R : ℝ) * S₂ ^ 2 :=
        sum_norm_diffCoeff_sq_le F c
          (fun ν hν ↦ card_filter_sub_eq_le_hadamardDiffMultBound hn m₀ F hF hν)
      have hdisj_neg : Disjoint (D₀.image fun ν ↦ -ν) B₀ := by
        refine Finset.disjoint_left.mpr fun k hk hkB ↦ ?_
        rcases Finset.mem_image.mp hk with ⟨ν, hνD₀, rfl⟩
        have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hνD₀).1
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hνD₀) with ⟨⟨u, v⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
        have h1 := le_abs_sub_of_mem_lacunaryTailSpectrum hn (hF hu) (hF hv) hν0
        have h2 : |(-((u - v : ℤ) : ℝ))| < M_B := by
          have hk_le : (-(u - v)).natAbs ≤ B₀.sup Int.natAbs := Finset.le_sup hkB
          have habs_eq : |(-((u - v : ℤ) : ℝ))| = ((-(u - v)).natAbs : ℝ) := by
            rw [← Int.cast_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [habs_eq]
          dsimp only [M_B]
          linarith [Nat.cast_le (α := ℝ).mpr hk_le]
        rw [abs_neg] at h2
        linarith [hm₀_bound, h1, h2]
      have hχE_sq : ∑ ν ∈ D₀, ‖fourierCoeff χE (-ν)‖ ^ 2 ≤ ε := by
        have himg : ∑ ν ∈ D₀, ‖fourierCoeff χE (-ν)‖ ^ 2 =
            ∑ k ∈ D₀.image (fun ν ↦ -ν), ‖fourierCoeff χE k‖ ^ 2 :=
          (Finset.sum_image (f := fun k ↦ ‖fourierCoeff χE k‖ ^ 2)
            fun _ _ _ _ h ↦ neg_inj.mp h).symm
        rw [himg]
        exact htail_B₀ _ hdisj_neg
      have hχDiff_sq : ∑ ν ∈ D₀, ‖fourierCoeff χDiff (-ν)‖ ^ 2 ≤ ε := by
        have himg : ∑ ν ∈ D₀, ‖fourierCoeff χDiff (-ν)‖ ^ 2 =
            ∑ k ∈ D₀.image (fun ν ↦ -ν), ‖fourierCoeff χDiff k‖ ^ 2 :=
          (Finset.sum_image (f := fun k ↦ ‖fourierCoeff χDiff k‖ ^ 2)
            fun _ _ _ _ h ↦ neg_inj.mp h).symm
        rw [himg]
        have hle1 := (hasSum_sq_fourierCoeff χDiff).summable.sum_le_tsum
          (D₀.image fun ν ↦ -ν) (fun _ _ ↦ sq_nonneg _)
        rw [tsum_sq_fourierCoeff χDiff, Lp.integral_norm_sq_eq_norm_sq] at hle1
        have hnorm_diff : ‖χDiff‖ ^ 2 = (haarAddCircle (E \ E')).toReal := by
          dsimp only [χDiff]
          rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
          simp only [Measure.real, norm_one, one_mul, ENNReal.toReal_ofNat]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
          norm_num
        calc
          ∑ k ∈ D₀.image (fun ν ↦ -ν), ‖fourierCoeff χDiff k‖ ^ 2
            ≤ (haarAddCircle (E \ E')).toReal := hle1.trans_eq hnorm_diff
          _ ≤ η := hdef
          _ ≤ ε := min_le_right _ _
      let X₁ : ℝ := ∑ ν ∈ D₀, ‖diffCoeff F c ν‖ * ‖fourierCoeff χE (-ν)‖
      let X₂ : ℝ := ∑ ν ∈ D₀, ‖diffCoeff F c ν‖ * ‖fourierCoeff χDiff (-ν)‖
      have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hX₁_le : X₁ ≤ (μE / 8) * S₂ := by
        have hsq : X₁ ^ 2 ≤ ((μE / 8) * S₂) ^ 2 := by
          calc
            X₁ ^ 2 ≤ (∑ ν ∈ D₀, ‖diffCoeff F c ν‖ ^ 2) * ∑ ν ∈ D₀, ‖fourierCoeff χE (-ν)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
            _ ≤ ((R : ℝ) * S₂ ^ 2) * ε :=
              mul_le_mul hd_sq hχE_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            _ = ((μE / 8) * S₂) ^ 2 := by
              dsimp only [ε]; field_simp [hR_pos.ne']; ring
        simp only [sq] at hsq
        exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq
      have hX₂_le : X₂ ≤ (μE / 8) * S₂ := by
        have hsq : X₂ ^ 2 ≤ ((μE / 8) * S₂) ^ 2 := by
          calc
            X₂ ^ 2 ≤ (∑ ν ∈ D₀, ‖diffCoeff F c ν‖ ^ 2) *
                ∑ ν ∈ D₀, ‖fourierCoeff χDiff (-ν)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
            _ ≤ ((R : ℝ) * S₂ ^ 2) * ε :=
              mul_le_mul hd_sq hχDiff_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            _ = ((μE / 8) * S₂) ^ 2 := by
              dsimp only [ε]; field_simp [hR_pos.ne']; ring
        simp only [sq] at hsq
        exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq
      calc
        ‖∑ ν ∈ D₀, diffCoeff F c ν * fourierCoeff χE' (-ν)‖
          ≤ ∑ ν ∈ D₀, ‖diffCoeff F c ν‖ * ‖fourierCoeff χE' (-ν)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
            rw [norm_mul]
        _ ≤ X₁ + X₂ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun ν _ ↦ ?_
            have hsub_c : fourierCoeff χE' (-ν) = fourierCoeff χE (-ν) - fourierCoeff χDiff (-ν) :=
              eq_sub_of_add_eq (hcoeff_split (-ν)).symm
            rw [hsub_c, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (μE / 4) * S₂ := by linarith
    have hre := congrArg Complex.re hint_eq
    rw [hsum_D] at hre
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre_ge : -‖∑ ν ∈ D₀, diffCoeff F c ν * fourierCoeff χE' (-ν)‖ ≤
        (∑ ν ∈ D₀, diffCoeff F c ν * fourierCoeff χE' (-ν)).re :=
      neg_le.mp ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have hmeas_E' : (3 / 4) * μE ≤ (haarAddCircle E').toReal := by
      have hadd : (haarAddCircle E').toReal + (haarAddCircle (E \ E')).toReal = μE := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← measure_union disjoint_sdiff_self_right (hE.diff hE'),
          Set.union_sdiff_cancel hE'_sub]
      have hη_le : (haarAddCircle (E \ E')).toReal ≤ μE / 4 := hdef.trans (min_le_left _ _)
      linarith
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmain_ge : (3 / 4) * μE * S₂ ≤ (haarAddCircle E').toReal * S₂ :=
      mul_le_mul_of_nonneg_right hmeas_E' hS₂_nn
    nlinarith
  -- Pass from finite trigonometric polynomials to `g : Lp ℂ 2` along `atTop : Filter (Finset ℤ)`.
  let gFin : Finset ℤ → Lp ℂ 2 (haarAddCircle (T := T)) := fun s ↦
    ∑ u ∈ s.filter (· ∈ lacunaryTailSpectrum n m₀), fourierCoeff g u • fourierLp (T := T) 2 u
  have htend_g : Tendsto gFin atTop (𝓝 g) := by
    refine (hasSum_fourier_series_L2 g).congr fun s ↦ ?_
    dsimp only [gFin]
    symm
    refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
    by_contra hk
    exact hne (by simp [hg_spec k hk])
  have htend_lhs : Tendsto
      (fun s : Finset ℤ ↦ (μE / 4) * ∫ x : AddCircle T, ‖gFin s x‖ ^ 2 ∂haarAddCircle)
      atTop (𝓝 ((μE / 4) * ∫ x : AddCircle T, ‖g x‖ ^ 2 ∂haarAddCircle)) := by
    refine Filter.Tendsto.const_mul (μE / 4) ?_
    simp_rw [Lp.integral_norm_sq_eq_norm_sq]
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp htend_g
  have htend_rhs : Tendsto
      (fun s : Finset ℤ ↦ ∫ x in E', ‖gFin s x‖ ^ 2 ∂haarAddCircle)
      atTop (𝓝 (∫ x in E', ‖g x‖ ^ 2 ∂haarAddCircle)) := by
    refine tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
      ((Lp.memLp g).restrict E') (fun s ↦ (Lp.memLp (gFin s)).restrict E') ?_
    have hle_norm : ∀ s : Finset ℤ,
        eLpNorm ((gFin s : AddCircle T → ℂ) - (g : AddCircle T → ℂ)) 2
          ((haarAddCircle (T := T)).restrict E') ≤ ‖gFin s - g‖ₑ := by
      intro s
      calc
        eLpNorm ((gFin s : AddCircle T → ℂ) - (g : AddCircle T → ℂ)) 2
            ((haarAddCircle (T := T)).restrict E')
          ≤ eLpNorm ((gFin s : AddCircle T → ℂ) - (g : AddCircle T → ℂ)) 2 haarAddCircle :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = ‖gFin s - g‖ₑ := by
            rw [MeasureTheory.Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub (gFin s) g)]
    have htend_enorm : Tendsto (fun s : Finset ℤ ↦ ‖gFin s - g‖ₑ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : Finset ℤ ↦ ‖gFin s - g‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp htend_g
      simpa [ofReal_norm] using ENNReal.tendsto_ofReal h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enorm
      (fun _ ↦ bot_le) hle_norm
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  let F := s.filter (· ∈ lacunaryTailSpectrum n m₀)
  have hF : (F : Set ℤ) ⊆ lacunaryTailSpectrum n m₀ := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hae_s : (gFin s : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ ∑ u ∈ F, fourierCoeff g u * fourier u x :=
    coeFn_finset_sum_smul_fourierLp (T := T) F (fourierCoeff g)
  have hlhs_eq : ∫ x : AddCircle T, ‖gFin s x‖ ^ 2 ∂haarAddCircle =
      ∑ u ∈ F, ‖fourierCoeff g u‖ ^ 2 := by
    calc
      ∫ x : AddCircle T, ‖gFin s x‖ ^ 2 ∂haarAddCircle
        = ∫ x : AddCircle T, ‖∑ u ∈ F, fourierCoeff g u * fourier u x‖ ^ 2 ∂haarAddCircle :=
            integral_congr_ae (hae_s.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ∑ u ∈ F, ‖fourierCoeff g u‖ ^ 2 := integral_norm_sq_sum_fourier F (fourierCoeff g)
  have hrhs_eq : ∫ x in E', ‖gFin s x‖ ^ 2 ∂haarAddCircle =
      ∫ x in E', ‖∑ u ∈ F, fourierCoeff g u * fourier u x‖ ^ 2 ∂haarAddCircle :=
    setIntegral_congr_ae hE' (hae_s.mono fun x hx _ ↦ by rw [hx])
  rw [hlhs_eq, hrhs_eq]
  exact hpoly F hF (fourierCoeff g)

end LambdaFourAndObservability

/-! ### Zygmund's Lacunary Zero-Set Theorem and Level-Set Corollaries -/

section LacunaryZeroSet

variable {T : ℝ} [hT : Fact (0 < T)]

private theorem nullSingletonClass_haarAddCircle :
    NullSingletonClass (haarAddCircle (T := T)) := by
  refine ⟨fun x ↦ ?_⟩
  have hvol : (volume : Measure (AddCircle T)) {x} = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      (volume : Measure (AddCircle T)) {x}
        ≤ volume (Metric.closedBall x 0) :=
          measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl))
      _ = ENNReal.ofReal (min T (2 * 0)) := AddCircle.volume_closedBall T 0
      _ = 0 := by simp [min_eq_right hT.out.le]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    mul_eq_zero, ENNReal.ofReal_eq_zero] at hvol
  exact hvol.resolve_left (not_le_of_gt hT.out)

private theorem fourierCoeff_translateLp (s : AddCircle T)
    (u : Lp ℂ 2 (haarAddCircle (T := T))) (m : ℤ) :
    fourierCoeff (Measure.translateLp (haarAddCircle (T := T)) 2 s u) m =
      fourier m s * fourierCoeff u m := by
  have hcoe := Measure.coeFn_translateLp (mu := haarAddCircle (T := T)) (p := 2) s u
  have h1 : fourierCoeff (Measure.translateLp (haarAddCircle (T := T)) 2 s u) m =
      ∫ x : AddCircle T, fourier (-m) x * u (x + s) ∂haarAddCircle := by
    rw [fourierCoeff]
    refine integral_congr_ae (hcoe.mono fun x hx ↦ ?_)
    dsimp only [Function.comp_def] at hx ⊢
    rw [hx, smul_eq_mul]
  have h2 : ∀ x : AddCircle T,
      fourier (-m) x * u (x + s) = fourier m s * (fourier (-m) (x + s) * u (x + s)) := by
    intro x
    have hfou : fourier (-m) (x + s) = fourier (-m) x * fourier (-m) s := by
      rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    have hms : fourier m s * fourier (-m) s = 1 := by
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    rw [hfou]
    calc
      fourier (-m) x * u (x + s)
        = (fourier m s * fourier (-m) s) * (fourier (-m) x * u (x + s)) := by rw [hms, one_mul]
      _ = fourier m s * (fourier (-m) x * fourier (-m) s * u (x + s)) := by ring
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, integral_add_right_eq_self (fun x ↦ fourier (-m) x * u x) s]
  simp [fourierCoeff, smul_eq_mul]

private def annihStep (s : AddCircle T) (k : ℤ)
    (u : Lp ℂ 2 (haarAddCircle (T := T))) : Lp ℂ 2 (haarAddCircle (T := T)) :=
  Measure.translateLp (haarAddCircle (T := T)) 2 s u - (fourier k s) • u

private def annih (L : List ℤ) (s : AddCircle T)
    (u : Lp ℂ 2 (haarAddCircle (T := T))) : Lp ℂ 2 (haarAddCircle (T := T)) :=
  L.foldr (fun k v ↦ annihStep s k v) u

private theorem fourierCoeff_annihStep (s : AddCircle T) (k : ℤ)
    (u : Lp ℂ 2 (haarAddCircle (T := T))) (m : ℤ) :
    fourierCoeff (annihStep s k u) m = (fourier m s - fourier k s) * fourierCoeff u m := by
  rw [annihStep, fourierCoeff_sub_lp, fourierCoeff_smul_lp, fourierCoeff_translateLp, sub_mul]

private theorem fourierCoeff_annih (L : List ℤ) (s : AddCircle T)
    (u : Lp ℂ 2 (haarAddCircle (T := T))) (m : ℤ) :
    fourierCoeff (annih L s u) m =
      (L.map (fun k ↦ fourier m s - fourier k s)).prod * fourierCoeff u m := by
  induction L with
  | nil => simp [annih]
  | cons k L ih =>
      simp only [annih, List.foldr_cons, List.map_cons, List.prod_cons]
      rw [← annih, fourierCoeff_annihStep, ih, mul_assoc]

private def shiftedInter (E : Set (AddCircle T)) (s : AddCircle T) (m : ℕ) :
    Set (AddCircle T) :=
  ⋂ c ∈ Finset.range (m + 1), (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E

omit hT in
private theorem shiftedInter_measurable {E : Set (AddCircle T)} (hE : MeasurableSet E)
    (s : AddCircle T) (m : ℕ) : MeasurableSet (shiftedInter E s m) :=
  Finset.measurableSet_biInter _ fun _ _ ↦ (continuous_add_const _).measurable hE

omit hT in
private theorem shiftedInter_subset (E : Set (AddCircle T)) (s : AddCircle T) (m : ℕ) :
    shiftedInter E s m ⊆ E := by
  intro x hx
  have hx0 := Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  simpa using hx0

omit hT in
private theorem shiftedInter_succ {E : Set (AddCircle T)} {s : AddCircle T} {m : ℕ}
    {x : AddCircle T} (hx : x ∈ shiftedInter E s (m + 1)) :
    x ∈ shiftedInter E s m ∧ x + s ∈ shiftedInter E s m := by
  simp only [shiftedInter, Set.mem_iInter, Set.mem_preimage] at hx ⊢
  refine ⟨fun c hc ↦ hx c (Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega)),
    fun c hc ↦ ?_⟩
  have h1 := hx (c + 1) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega))
  rw [add_nsmul, one_nsmul, add_comm (c • s) s, ← add_assoc] at h1
  exact h1

private theorem ae_eq_zero_on_shiftedInter_annih {E : Set (AddCircle T)} (s : AddCircle T)
    (u : Lp ℂ 2 (haarAddCircle (T := T))) (huE : ∀ᵐ x ∂haarAddCircle, x ∈ E → u x = 0) :
    ∀ L : List ℤ,
      ∀ᵐ x ∂haarAddCircle, x ∈ shiftedInter E s L.length → (annih L s u) x = 0 := by
  intro L
  induction L with
  | nil =>
      filter_upwards [huE] with x hx hmem
      exact hx (shiftedInter_subset E s 0 hmem)
  | cons k L ih =>
      let v := annih L s u
      have ih_shift : ∀ᵐ x ∂haarAddCircle,
          x + s ∈ shiftedInter E s L.length → v (x + s) = 0 :=
        (measurePreserving_add_right (haarAddCircle (T := T)) s).quasiMeasurePreserving.ae ih
      have htrans := Measure.coeFn_translateLp (mu := haarAddCircle (T := T)) (p := 2) s v
      have hsub := Lp.coeFn_sub
        (Measure.translateLp (haarAddCircle (T := T)) 2 s v) ((fourier k s) • v)
      have hsmul := Lp.coeFn_smul (fourier k s) v
      filter_upwards [ih, ih_shift, htrans, hsub, hsmul] with x hx1 hx2 htx hsubx hsmx hx_mem
      obtain ⟨hxm, hxsm⟩ := shiftedInter_succ hx_mem
      have h1 : v x = 0 := hx1 hxm
      have h2 : v (x + s) = 0 := hx2 hxsm
      change (annihStep s k v) x = 0
      dsimp only [annihStep]
      rw [hsubx, Pi.sub_apply, htx, Function.comp_apply, hsmx, Pi.smul_apply, smul_eq_mul, h1, h2]
      ring

private theorem measure_sdiff_shift_le {E : Set (AddCircle T)} (hE : MeasurableSet E)
    (h : AddCircle T) :
    (haarAddCircle (E \ (fun x : AddCircle T ↦ x + h) ⁻¹' E)).toReal ≤
      ‖Measure.translateLp (haarAddCircle (T := T)) 2 h
        (indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ)) -
        indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ)‖ ^ 2 := by
  let χE : Lp ℂ 2 (haarAddCircle (T := T)) := indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ)
  let diffLp : Lp ℂ 2 (haarAddCircle (T := T)) :=
    Measure.translateLp (haarAddCircle (T := T)) 2 h χE - χE
  let D : Set (AddCircle T) := E \ (fun x : AddCircle T ↦ x + h) ⁻¹' E
  have hD : MeasurableSet D := hE.diff ((continuous_add_const h).measurable hE)
  have htrans := Measure.coeFn_translateLp (mu := haarAddCircle (T := T)) (p := 2) h χE
  have hsub := Lp.coeFn_sub (Measure.translateLp (haarAddCircle (T := T)) 2 h χE) χE
  have hchi : (χE : AddCircle T → ℂ) =ᵐ[haarAddCircle] E.indicator fun _ ↦ (1 : ℂ) :=
    indicatorConstLp_coeFn
  have hchi_shift : ∀ᵐ x ∂haarAddCircle, χE (x + h) = E.indicator (fun _ ↦ (1 : ℂ)) (x + h) :=
    (measurePreserving_add_right (haarAddCircle (T := T)) h).quasiMeasurePreserving.ae
      (p := fun y ↦ χE y = E.indicator (fun _ ↦ (1 : ℂ)) y) hchi
  have hae_on : ∀ᵐ x ∂haarAddCircle, x ∈ D → (1 : ℝ) = ‖diffLp x‖ ^ 2 := by
    filter_upwards [htrans, hsub, hchi, hchi_shift] with x htx hsubx hcx hcsx hxD
    have hxE : x ∈ E := hxD.1
    have hxhE : x + h ∉ E := hxD.2
    change (1 : ℝ) = ‖(Measure.translateLp (haarAddCircle (T := T)) 2 h χE - χE) x‖ ^ 2
    rw [hsubx, Pi.sub_apply, htx, Function.comp_apply, hcsx, hcx,
      Set.indicator_of_mem hxE, Set.indicator_of_notMem hxhE]
    norm_num
  have hint1 : (haarAddCircle D).toReal = ∫ _x in D, (1 : ℝ) ∂haarAddCircle := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hint2 : ∫ _x in D, (1 : ℝ) ∂haarAddCircle = ∫ x in D, ‖diffLp x‖ ^ 2 ∂haarAddCircle :=
    setIntegral_congr_ae hD hae_on
  have hint_all : Integrable (fun x : AddCircle T ↦ ‖diffLp x‖ ^ 2) haarAddCircle :=
    (Lp.memLp diffLp).norm.integrable_sq
  have hle : ∫ x in D, ‖diffLp x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x : AddCircle T, ‖diffLp x‖ ^ 2 ∂haarAddCircle :=
    setIntegral_le_integral hint_all (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnorm_sq : ∫ x : AddCircle T, ‖diffLp x‖ ^ 2 ∂haarAddCircle =
      ‖Measure.translateLp (haarAddCircle (T := T)) 2 h
        (indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ)) -
        indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ)‖ ^ 2 := by
    have h0 := Lp.integral_norm_sq_eq_norm_sq diffLp
    dsimp only [diffLp, χE] at h0
    exact h0
  exact (hint1.trans hint2).trans_le (hle.trans_eq hnorm_sq)

private theorem measure_sdiff_shiftedInter_le (E : Set (AddCircle T))
    (s : AddCircle T) (m : ℕ) {ε : ℝ}
    (hstep : ∀ c ∈ Finset.range (m + 1),
      (haarAddCircle (E \ (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E)).toReal ≤ ε) :
    (haarAddCircle (E \ shiftedInter E s m)).toReal ≤ ((m + 1 : ℕ) : ℝ) * ε := by
  have hsub : E \ shiftedInter E s m ⊆
      ⋃ c ∈ Finset.range (m + 1), (E \ (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E) := by
    intro x hx
    rcases hx with ⟨hxE, hx_not⟩
    rw [shiftedInter, Set.mem_iInter₂] at hx_not
    push Not at hx_not
    rcases hx_not with ⟨c, hc, hxc⟩
    exact Set.mem_biUnion hc ⟨hxE, hxc⟩
  have hm_le : haarAddCircle (E \ shiftedInter E s m) ≤
      ∑ c ∈ Finset.range (m + 1),
        haarAddCircle (E \ (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have htoReal : (haarAddCircle (E \ shiftedInter E s m)).toReal ≤
      ∑ c ∈ Finset.range (m + 1),
        (haarAddCircle (E \ (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E)).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm_le
  calc
    (haarAddCircle (E \ shiftedInter E s m)).toReal
      ≤ ∑ c ∈ Finset.range (m + 1),
          (haarAddCircle (E \ (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E)).toReal := htoReal
    _ ≤ ∑ _c ∈ Finset.range (m + 1), ε := Finset.sum_le_sum hstep
    _ = ((m + 1 : ℕ) : ℝ) * ε := by simp [mul_comm]

private theorem eq_zero_of_finite_spectrum_of_ae_eq_zero_on_pos
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (S : Finset ℤ)
    (hcase : ∀ k ∉ S, fourierCoeff f k = 0)
    {E : Set (AddCircle T)} (hE : MeasurableSet E) (hE_pos : 0 < haarAddCircle E)
    (hfE : ∀ᵐ x ∂haarAddCircle, x ∈ E → f x = 0) : f = 0 := by
  classical
  let gS : Lp ℂ 2 (haarAddCircle (T := T)) :=
    ∑ k ∈ S, fourierCoeff f k • fourierLp (T := T) 2 k
  have hsum : HasSum (fun k : ℤ ↦ fourierCoeff f k • fourierLp (T := T) 2 k) gS :=
    hasSum_sum_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hcase k hk]
  have hf_eq_gS : f = gS := (hasSum_fourier_series_L2 f).unique hsum
  let P : AddCircle T → ℂ := fun x ↦ ∑ k ∈ S, fourierCoeff f k * fourier k x
  have hae_fP : (f : AddCircle T → ℂ) =ᵐ[haarAddCircle] P := by
    rw [hf_eq_gS]
    exact coeFn_finset_sum_smul_fourierLp (T := T) S (fourierCoeff f)
  let Z : Set (AddCircle T) := E ∩ {x : AddCircle T | P x = 0}
  have hae_P0 : ∀ᵐ x ∂haarAddCircle, x ∈ E → P x = 0 := by
    filter_upwards [hfE, hae_fP] with x hx1 hx2 hxE
    rw [← hx2]
    exact hx1 hxE
  have hnull : haarAddCircle (E \ Z) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_P0)
    intro himp
    exact hx.2 ⟨hx.1, himp hx.1⟩
  have hZ_meas : MeasurableSet Z := hE.inter
    ((isClosed_singleton.preimage (continuous_finsetSum S fun k _ ↦
      continuous_const.mul (fourier k).continuous)).measurableSet)
  have hZ_pos : 0 < haarAddCircle Z := by
    have hEZ : haarAddCircle E = haarAddCircle Z := by
      have h1 : E = Z ∪ (E \ Z) := by
        ext x
        simp only [Z, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        tauto
      rw [h1, measure_union disjoint_sdiff_self_right (hE.diff hZ_meas), hnull, add_zero]
    rwa [← hEZ]
  have hZ_inf : Z.Infinite := fun hfin ↦ hZ_pos.ne'
    (@Set.Countable.measure_zero _ _ _ hfin.countable _ nullSingletonClass_haarAddCircle)
  let ι : AddCircle T → ℂ := fun x ↦ (toCircle x : ℂ)
  have himg_inf : (ι '' Z).Infinite :=
    hZ_inf.image (Subtype.coe_injective.comp (AddCircle.injective_toCircle hT.out.ne')).injOn
  let M : ℕ := S.sup Int.natAbs
  let Q : Polynomial ℂ :=
    ∑ k ∈ S, Polynomial.C (fourierCoeff f k) * Polynomial.X ^ (k + (M : ℤ)).toNat
  have hQ_roots : ι '' Z ⊆ {z : ℂ | Q.IsRoot z} := by
    rintro z ⟨x, hxZ, rfl⟩
    have hι_ne : ι x ≠ 0 := Circle.coe_ne_zero (toCircle x)
    have hterm : ∀ k ∈ S,
        (ι x) ^ M * (fourierCoeff f k * fourier k x) =
          Polynomial.eval (ι x)
            (Polynomial.C (fourierCoeff f k) * Polynomial.X ^ (k + (M : ℤ)).toNat) := by
      intro k hk
      have hk_abs : k.natAbs ≤ M := Finset.le_sup hk
      have hk_nonneg : 0 ≤ k + (M : ℤ) := by omega
      rw [fourier_apply, toCircle_zsmul, Circle.coe_zpow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast (ι x) M,
        ← zpow_natCast (ι x) (k + (M : ℤ)).toNat, Int.toNat_of_nonneg hk_nonneg]
      calc
        (ι x) ^ (M : ℤ) * (fourierCoeff f k * (ι x) ^ k)
          = fourierCoeff f k * ((ι x) ^ k * (ι x) ^ (M : ℤ)) := by ring
        _ = fourierCoeff f k * (ι x) ^ (k + (M : ℤ)) := by rw [← zpow_add₀ hι_ne]
    have hsum_eval : Polynomial.eval (ι x) Q = (ι x) ^ M * P x := by
      dsimp only [Q, P]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ (hterm k hk).symm
    change Polynomial.eval (ι x) Q = 0
    rw [hsum_eval, hxZ.2, mul_zero]
  have hQ_zero : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q (himg_inf.mono hQ_roots)
  have hcoeff_S : ∀ k ∈ S, fourierCoeff f k = 0 := by
    intro k hk
    have hdeg_inj : ∀ k' ∈ S, (k' + (M : ℤ)).toNat = (k + (M : ℤ)).toNat → k' = k := by
      intro k' hk' heq
      have h1 : k'.natAbs ≤ M := Finset.le_sup hk'
      have h2 : k.natAbs ≤ M := Finset.le_sup hk
      omega
    have hq_coeff : Q.coeff (k + (M : ℤ)).toNat = fourierCoeff f k := by
      change (Polynomial.lcoeff ℂ (k + (M : ℤ)).toNat) Q = fourierCoeff f k
      dsimp only [Q]
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' hk' hne
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (hdeg_inj k' hk' heq.symm) hne)]
      · intro hk_absurd
        exact absurd hk hk_absurd
    rw [← hq_coeff, hQ_zero, Polynomial.coeff_zero]
  have hcoeff_all : ∀ k : ℤ, fourierCoeff f k = 0 := fun k ↦
    if hk : k ∈ S then hcoeff_S k hk else hcase k hk
  have hnorm_sq : ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle = 0 := by
    rw [← tsum_sq_fourierCoeff f]
    simp [hcoeff_all]
  rw [Lp.integral_norm_sq_eq_norm_sq] at hnorm_sq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Zygmund's positive-measure zero-set uniqueness theorem: if `f ∈ L²(AddCircle T)` has Fourier
spectrum supported in `lacunarySpectrum n` for a Hadamard lacunary sequence `n` and vanishes
almost everywhere on a measurable set `E` of positive Haar measure, then `f = 0`. -/
theorem eq_zero_of_isHadamardLacunary_of_ae_eq_zero_on_pos {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hf : ∀ k ∉ lacunarySpectrum n, fourierCoeff f k = 0)
    {E : Set (AddCircle T)} (hE : MeasurableSet E) (hE_pos : 0 < haarAddCircle E)
    (hfE : ∀ᵐ x ∂haarAddCircle, x ∈ E → f x = 0) : f = 0 := by
  classical
  have hT_pos : 0 < T := hT.out
  by_contra hf_ne
  obtain ⟨m₀, η, hη_pos, hobs⟩ := exists_tail_L2_observability_of_isHadamardLacunary hn hE hE_pos
  let S : Finset ℤ := insert 0
    ((Finset.range m₀).image (fun j ↦ (n j : ℤ)) ∪
      (Finset.range m₀).image (fun j ↦ -(n j : ℤ)))
  have htail_diff : ∀ k ∈ lacunarySpectrum n, k ∉ S → k ∈ lacunaryTailSpectrum n m₀ := by
    intro k hk hkS
    have hk0 : k ≠ 0 := fun h0 ↦ hkS (h0 ▸ Finset.mem_insert_self 0 _)
    rcases mem_lacunarySpectrum_iff.mp hk with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · contradiction
    · have hjm : m₀ ≤ j := by
        by_contra hlt
        exact hkS (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)))
      exact mem_lacunaryTailSpectrum_iff.mpr (Or.inl ⟨j - m₀, by rw [Nat.sub_add_cancel hjm]⟩)
    · have hjm : m₀ ≤ j := by
        by_contra hlt
        exact hkS (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)))
      exact mem_lacunaryTailSpectrum_iff.mpr (Or.inr ⟨j - m₀, by rw [Nat.sub_add_cancel hjm]⟩)
  by_cases hcase : ∀ k ∉ S, fourierCoeff f k = 0
  · exact hf_ne (eq_zero_of_finite_spectrum_of_ae_eq_zero_on_pos f S hcase hE hE_pos hfE)
  · push Not at hcase
    rcases hcase with ⟨m₁, hm₁_notS, hm₁_ne⟩
    have hm₁_spec : m₁ ∈ lacunarySpectrum n := by
      by_contra hnot
      exact hm₁_ne (hf m₁ hnot)
    let L : List ℤ := S.toList
    let χE : Lp ℂ 2 (haarAddCircle (T := T)) :=
      indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ)
    let ε : ℝ := η / ((L.length : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hcont : ContinuousAt
        (fun t : ℝ ↦ Measure.translateLp (haarAddCircle (T := T)) 2 (t : AddCircle T) χE) 0 :=
      ((Measure.continuous_translateLp (by norm_num) χE).comp
        (AddCircle.continuous_mk' T)).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (Real.sqrt ε) (Real.sqrt_pos.mpr hε_pos)
    let M_diff : ℕ := S.sup (fun k ↦ (m₁ - k).natAbs)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((L.length : ℝ) * T / δ)
    let N : ℕ := max (max 1 M_diff) N₀ + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_diff : ∀ k ∈ S, (m₁ - k).natAbs < N := fun k hk ↦
      lt_of_le_of_lt ((Finset.le_sup hk).trans ((le_max_right 1 M_diff).trans
        (le_max_left _ N₀))) (Nat.lt_succ_self _)
    have hN_small : (L.length : ℝ) * (T / N) < δ := by
      have h1 : (L.length : ℝ) * T < δ * (N : ℝ) := by
        have h1' : (L.length : ℝ) * T / δ < (N : ℝ) :=
          hN₀.trans_le (Nat.cast_le.mpr ((le_max_right _ N₀).trans (Nat.le_succ _)))
        exact mul_comm (N : ℝ) δ ▸ (div_lt_iff₀ hδ_pos).mp h1'
      calc
        (L.length : ℝ) * (T / N) = ((L.length : ℝ) * T) / N := by ring
        _ < δ := (div_lt_iff₀ hN_pos).mpr h1
    let s : AddCircle T := ((T / N : ℝ) : AddCircle T)
    let E' : Set (AddCircle T) := shiftedInter E s L.length
    have hE'_meas : MeasurableSet E' := shiftedInter_measurable hE s L.length
    have hE'_sub : E' ⊆ E := shiftedInter_subset E s L.length
    have hstep_le : ∀ c ∈ Finset.range (L.length + 1),
        (haarAddCircle (E \ (fun x : AddCircle T ↦ x + (c : ℕ) • s) ⁻¹' E)).toReal ≤ ε := by
      intro c hc
      have hc_le : c ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      let t : ℝ := (c : ℝ) * (T / N)
      have ht_nsmul : (c : ℕ) • s = (t : AddCircle T) := by
        dsimp only [s, t]
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [t]; positivity)]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc_le) (by positivity)).trans_lt
          hN_small
      have hnorm_lt : ‖Measure.translateLp (haarAddCircle (T := T)) 2 (t : AddCircle T) χE - χE‖ <
          Real.sqrt ε := by
        have h0 := hδ ht_dist
        have hzero : ((0 : ℝ) : AddCircle T) = 0 := QuotientAddGroup.mk_zero _
        rwa [hzero, Measure.translateLp_zero, dist_eq_norm] at h0
      have hsq_le : ‖Measure.translateLp (haarAddCircle (T := T)) 2 (t : AddCircle T) χE - χE‖ ^ 2 ≤
          ε := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_lt.le 2
        rwa [Real.sq_sqrt hε_pos.le] at h1
      rw [ht_nsmul]
      exact (measure_sdiff_shift_le hE (t : AddCircle T)).trans hsq_le
    have hdef_le : (haarAddCircle (E \ E')).toReal ≤ η := by
      calc
        (haarAddCircle (E \ E')).toReal ≤ ((L.length + 1 : ℕ) : ℝ) * ε :=
          measure_sdiff_shiftedInter_le E s L.length hstep_le
        _ = η := by
          dsimp only [ε]
          push_cast
          field_simp [show (L.length : ℝ) + 1 ≠ 0 by positivity]
    let g : Lp ℂ 2 (haarAddCircle (T := T)) := annih L s f
    have hg_tail : ∀ k ∉ lacunaryTailSpectrum n m₀, fourierCoeff g k = 0 := by
      intro k hk_not
      by_cases hk_spec : k ∈ lacunarySpectrum n
      · have hkS : k ∈ S := by
          by_contra hk_notS
          exact hk_not (htail_diff k hk_spec hk_notS)
        have hprod0 : (L.map (fun j ↦ fourier k s - fourier j s)).prod = 0 :=
          List.prod_eq_zero (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hkS, sub_self _⟩)
        dsimp only [g]
        rw [fourierCoeff_annih, hprod0, zero_mul]
      · dsimp only [g]
        rw [fourierCoeff_annih, hf k hk_spec, mul_zero]
    have hg_zero : ∀ᵐ x ∂haarAddCircle, x ∈ E' → g x = 0 :=
      ae_eq_zero_on_shiftedInter_annih s f hfE L
    have hobs_g := hobs hE'_meas hE'_sub hdef_le g hg_tail
    have hint_E' : ∫ x in E', ‖g x‖ ^ 2 ∂haarAddCircle = 0 := by
      have hae_E' : ∀ᵐ x ∂(haarAddCircle.restrict E'), ‖g x‖ ^ 2 = (0 : ℝ) := by
        rw [ae_restrict_iff' hE'_meas]
        filter_upwards [hg_zero] with x hx hxE'
        rw [hx hxE', norm_zero, sq, zero_mul]
      rw [integral_congr_ae hae_E', integral_zero]
    rw [hint_E'] at hobs_g
    have hμE_pos : 0 < (haarAddCircle E).toReal / 4 := by
      have := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top _ _)
      linarith
    have hint_g0 : ∫ x : AddCircle T, ‖g x‖ ^ 2 ∂haarAddCircle = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hobs_g hμE_pos) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hm₁_zero : fourierCoeff g m₁ = 0 := by
      have hle : ‖fourierCoeff g m₁‖ ^ 2 ≤ ∑' k : ℤ, ‖fourierCoeff g k‖ ^ 2 :=
        (hasSum_sq_fourierCoeff g).summable.le_tsum m₁ (fun _ _ ↦ sq_nonneg _)
      rw [tsum_sq_fourierCoeff g, hint_g0] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hm₁_prod_ne : (L.map (fun k ↦ fourier m₁ s - fourier k s)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro hmem
      rcases List.mem_map.mp hmem with ⟨k, hkL, hk_eq⟩
      have hkS : k ∈ S := Finset.mem_toList.mp hkL
      have hdiff_ne : m₁ - k ≠ 0 := fun h0 ↦ hm₁_notS (sub_eq_zero.mp h0 ▸ hkS)
      have hfou_eq : fourier m₁ s = fourier k s := sub_eq_zero.mp hk_eq
      have hfou_one : fourier (m₁ - k) s = 1 := by
        calc
          fourier (m₁ - k) s = fourier (m₁ + -k) s := by ring_nf
          _ = fourier m₁ s * fourier (-k) s := fourier_add
          _ = fourier k s * fourier (-k) s := by rw [hfou_eq]
          _ = fourier (k + -k) s := fourier_add.symm
          _ = 1 := by simp
      dsimp only [s] at hfou_one
      rw [fourier_coe_apply] at hfou_one
      obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp hfou_one
      have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
      have hpi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hr' : (((m₁ - k : ℤ) : ℂ) / (N : ℂ)) = (r : ℂ) := by
        have h1 : 2 * Real.pi * Complex.I * (((m₁ - k : ℤ) : ℂ) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (r : ℂ) := by
          calc
            2 * Real.pi * Complex.I * (((m₁ - k : ℤ) : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * ((m₁ - k : ℤ) : ℂ) * ((T / N : ℝ) : ℂ) / (T : ℂ) := by
                  push_cast
                  field_simp [hT_ne, hN_pos.ne']
            _ = (r : ℂ) * (2 * Real.pi * Complex.I) := hr
            _ = 2 * Real.pi * Complex.I * (r : ℂ) := by ring
        exact mul_left_cancel₀ hpi_ne h1
      have hdiv : (m₁ - k : ℤ) = r * (N : ℤ) := by
        have h2 : ((m₁ - k : ℤ) : ℂ) = ((r * (N : ℤ) : ℤ) : ℂ) := by
          rw [Int.cast_mul, Int.cast_natCast]
          exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hN_pos.ne')).mp hr'
        exact_mod_cast h2
      have hnat : (m₁ - k).natAbs = r.natAbs * N := by
        rw [hdiv, Int.natAbs_mul, Int.natAbs_natCast]
      have hr_pos : 1 ≤ r.natAbs := by
        by_contra h0
        have hr0 : r.natAbs = 0 := by omega
        rw [hr0, zero_mul] at hnat
        exact hdiff_ne (Int.natAbs_eq_zero.mp hnat)
      exact absurd (hN_diff k hkS) (not_lt_of_ge (hnat ▸ Nat.le_mul_of_pos_left N hr_pos))
    dsimp only [g] at hm₁_zero
    rw [fourierCoeff_annih, mul_eq_zero] at hm₁_zero
    exact hm₁_zero.elim hm₁_prod_ne hm₁_ne

/-- Fourier-coefficient formulation of Zygmund's positive-measure zero-set theorem: if
`f ∈ L²(AddCircle T)` has spectrum in `lacunarySpectrum n` and vanishes almost everywhere on a
measurable set of positive Haar measure, then every Fourier coefficient of `f` vanishes. -/
theorem fourierCoeff_eq_zero_of_isHadamardLacunary_of_ae_eq_zero_on_pos {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hf : ∀ k ∉ lacunarySpectrum n, fourierCoeff f k = 0)
    {E : Set (AddCircle T)} (hE : MeasurableSet E) (hE_pos : 0 < haarAddCircle E)
    (hfE : ∀ᵐ x ∂haarAddCircle, x ∈ E → f x = 0) : ∀ k : ℤ, fourierCoeff f k = 0 := by
  have hf0 : f = 0 := eq_zero_of_isHadamardLacunary_of_ae_eq_zero_on_pos hn f hf hE hE_pos hfE
  subst hf0
  intro k
  rw [← fourierBasis_repr, map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- Level-set measure-zero theorem on `AddCircle T`: if `f ∈ L²(AddCircle T)` has Hadamard
lacunary spectrum `lacunarySpectrum n` and at least one nonzero Fourier coefficient at `k ≠ 0`,
then every level set `{x : AddCircle T | f x = c}` has Haar measure zero. -/
theorem haarAddCircle_levelSet_eq_zero_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hf : ∀ k ∉ lacunarySpectrum n, fourierCoeff f k = 0)
    (hnc : ∃ k ≠ 0, fourierCoeff f k ≠ 0) (c : ℂ) :
    haarAddCircle {x : AddCircle T | f x = c} = 0 := by
  let E : Set (AddCircle T) := {x : AddCircle T | f x = c}
  have hE : MeasurableSet E := (Lp.stronglyMeasurable f).measurable (measurableSet_singleton c)
  by_contra hne
  have hE_pos : 0 < haarAddCircle E := pos_iff_ne_zero.mpr hne
  let g : Lp ℂ 2 (haarAddCircle (T := T)) := f - c • fourierLp (T := T) 2 0
  have hg_spec : ∀ k ∉ lacunarySpectrum n, fourierCoeff g k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ zero_mem_lacunarySpectrum n)
    dsimp only [g]
    rw [fourierCoeff_sub_lp, fourierCoeff_smul_lp, fourierCoeff_fourierLp_eq, hf k hk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk0.symm), mul_zero, sub_zero]
  have hgE : ∀ᵐ x ∂haarAddCircle, x ∈ E → g x = 0 := by
    filter_upwards [Lp.coeFn_sub f (c • fourierLp (T := T) 2 0),
      Lp.coeFn_smul c (fourierLp (T := T) 2 0), coeFn_fourierLp (T := T) 2 0]
      with x hsub hsmul hfou hxE
    have hfx : f x = c := hxE
    dsimp only [g]
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hfou, fourier_zero, smul_eq_mul, mul_one, hfx,
      sub_self]
  have hcoeff0 :=
    fourierCoeff_eq_zero_of_isHadamardLacunary_of_ae_eq_zero_on_pos hn g hg_spec hE hE_pos hgE
  rcases hnc with ⟨k, hk0, hfk⟩
  have hgk := hcoeff0 k
  dsimp only [g] at hgk
  rw [fourierCoeff_sub_lp, fourierCoeff_smul_lp, fourierCoeff_fourierLp_eq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk0.symm), mul_zero, sub_zero] at hgk
  exact hfk hgk

/-- Non-lacunary sharpness witness on `AddCircle T`: without the lacunary spectral hypothesis,
there exist `f : Lp ℂ 2 haarAddCircle` with `f ≠ 0` and measurable `E` of positive Haar measure
on which `f` vanishes almost everywhere. -/
theorem exists_Lp_ne_zero_ae_eq_zero_on_pos_haarAddCircle :
    ∃ (f : Lp ℂ 2 (haarAddCircle (T := T))) (E : Set (AddCircle T)),
      MeasurableSet E ∧ 0 < haarAddCircle E ∧ f ≠ 0 ∧
        ∀ᵐ x ∂haarAddCircle, x ∈ E → f x = 0 := by
  let E : Set (AddCircle T) := Metric.closedBall (0 : AddCircle T) (T / 4)
  have hE : MeasurableSet E := measurableSet_closedBall
  have hvol_E : (volume : Measure (AddCircle T)) E = ENNReal.ofReal (T / 2) := by
    dsimp only [E]
    rw [AddCircle.volume_closedBall T (T / 4), min_eq_right (by linarith [hT.out])]
    ring_nf
  have hhaar_E : haarAddCircle E = ENNReal.ofReal (1 / 2) := by
    have h1 : ENNReal.ofReal T * haarAddCircle E = ENNReal.ofReal (T / 2) := by
      simpa [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] using hvol_E
    have h2 : haarAddCircle E * ENNReal.ofReal T = ENNReal.ofReal (1 / 2) * ENNReal.ofReal T := by
      rw [mul_comm _ (ENNReal.ofReal T), h1, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hT.out).ne' ENNReal.ofReal_ne_top).mp h2
  have hE_pos : 0 < haarAddCircle E := by
    rw [hhaar_E]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hEc_pos : 0 < haarAddCircle Eᶜ := by
    have hadd : haarAddCircle E + haarAddCircle Eᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self, measure_univ]
    have hlt1 : haarAddCircle E < 1 := by
      rw [hhaar_E]
      exact ENNReal.ofReal_lt_one.mpr (by norm_num)
    exact pos_iff_ne_zero.mpr fun h0 ↦ hlt1.ne (by simpa [h0] using hadd)
  let f : Lp ℂ 2 (haarAddCircle (T := T)) :=
    indicatorConstLp 2 hE.compl (measure_ne_top _ _) (1 : ℂ)
  refine ⟨f, E, hE, hE_pos, ?_, ?_⟩
  · intro hf0
    have hnorm : ‖f‖ = (haarAddCircle Eᶜ).toReal ^ ((1 : ℝ) / 2) := by
      dsimp only [f]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [Measure.real]
    have hpos : 0 < ‖f‖ := by
      rw [hnorm]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hEc_pos.ne' (measure_ne_top _ _)) _
    rw [hf0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := haarAddCircle (T := T))
      (hs := hE.compl) (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x hx hxE
    dsimp only [f]
    rw [hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxE)]

end LacunaryZeroSet

end AddCircle
