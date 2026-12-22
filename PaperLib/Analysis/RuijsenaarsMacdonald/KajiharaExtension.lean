/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.KajiharaString

/-!
# Parameter Extension of Kajihara--Noumi Duality for Canonical Hirota Functions

This module extends the terminating string specialization
`RuijsenaarsMacdonald.kajiharaNoumi_duality_neg_nat`
from `KajiharaString.lean` to arbitrary complex balancing parameters $\sum_i a_i = \sum_k b_k$
for the three canonical nonzero entire solutions of Hirota's three-term addition equation:
`UpperHalfPlane.jacobiOddTheta`, `Complex.sin`, and `id`.

The extension varies one balancing parameter at a time via
`UpperHalfPlane.eq_zero_of_quasiPeriodic_of_vanishes` for `UpperHalfPlane.jacobiOddTheta`,
via polynomial degree bounds in $e^{2 i z}$ for `Complex.sin`, and via polynomial degree bounds
in $z$ for `id`, followed by continuity on the dense open generic parameter locus.

## Main declarations

* `RuijsenaarsMacdonald.kajiharaNoumi_duality_jacobiOddTheta`: general $(m'+1, n'+1, r)$
  Kajihara--Noumi
  duality for `UpperHalfPlane.jacobiOddTheta` ($\tau \in \mathbb{H}$).
* `RuijsenaarsMacdonald.kajiharaNoumi_duality_sin`: general $(m'+1, n'+1, r)$ Kajihara--Noumi
  duality for
  `Complex.sin`.
* `RuijsenaarsMacdonald.kajiharaNoumi_duality_id`: general $(m'+1, n'+1, r)$ Kajihara--Noumi duality
  for `id`.
* `RuijsenaarsMacdonald.exists_avoiding_shift`: existence of a complex shift avoiding finitely many
  translates of the zero set of a nonzero entire function.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators PeriodPair Real UpperHalfPlane

namespace RuijsenaarsMacdonald

/-! ### 1. Open dense generic parameter loci -/

section GenericLocus

private lemma isOpen_dense_ne_zero_comp_shift {E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E]
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    {L : E → ℂ} (hL_cont : Continuous L) (v : E)
    (hL_shift : ∀ (p : E) (t : ℂ), L (p + t • v) = L p + t) :
    IsOpen {p : E | f (L p) ≠ 0} ∧ Dense {p : E | f (L p) ≠ 0} := by
  refine ⟨isOpen_compl_singleton.preimage (hf_diff.continuous.comp hL_cont), fun p ↦ ?_⟩
  have hf_an : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf_diff
  obtain ⟨z₀, hfz₀⟩ := hf_ne
  have hev : ∀ᶠ z in 𝓝[≠] (L p), f z ≠ 0 := Filter.not_frequently.mp fun h ↦
    hfz₀ (hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (L p)) h (Set.mem_univ z₀))
  have htend_add : Tendsto (fun t : ℂ ↦ L p + t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (L p)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht⟩
    have hc : Continuous (fun t : ℂ ↦ L p + t) := continuous_const.add continuous_id
    convert (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    simp
  have hev_t : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p + t • v ∈ {q : E | f (L q) ≠ 0} := by
    filter_upwards [htend_add.eventually hev] with t ht
    simpa [Set.mem_ofPred_eq, hL_shift p t] using ht
  have htend_p : Tendsto (fun t : ℂ ↦ p + t • v) (𝓝[≠] (0 : ℂ)) (𝓝 p) := by
    have h0 : p + (0 : ℂ) • v = p := by simp
    conv_rhs => rw [← h0]
    exact ((continuous_const.add
      (continuous_id.smul continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend_p hev_t

private lemma isOpen_dense_biInter {α E : Type*} [TopologicalSpace E]
    (s : Finset α) (P : α → Set E) (h : ∀ a ∈ s, IsOpen (P a) ∧ Dense (P a)) :
    IsOpen (⋂ a ∈ s, P a) ∧ Dense (⋂ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isOpen_univ, dense_univ]
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    have hset : (⋂ x ∈ insert a s, P x) = P a ∩ ⋂ x ∈ s, P x := by ext y; simp
    rw [hset]
    exact ⟨ha'.1.inter ih'.1, ha'.2.inter_of_isOpen_left ih'.2 ha'.1⟩

private def GoodParams (f : ℂ → ℂ) (m n B : ℕ) :
    Set ((Fin m → ℂ) × (Fin n → ℂ) × ℂ) :=
  {p | (∀ s : ℤ, s ≠ 0 → s.natAbs ≤ B → f ((s : ℂ) * p.2.2) ≠ 0) ∧
       (∀ i j : Fin m, i ≠ j → ∀ s : ℤ, s.natAbs ≤ B →
         f (p.1 i - p.1 j + (s : ℂ) * p.2.2) ≠ 0) ∧
       (∀ k l : Fin n, k ≠ l → ∀ s : ℤ, s.natAbs ≤ B →
         f (p.2.1 k - p.2.1 l + (s : ℂ) * p.2.2) ≠ 0) ∧
       (∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, s ≤ B →
         f (p.1 i + p.2.1 k + (s : ℂ) * p.2.2) ≠ 0)}

private lemma isOpen_dense_goodParams {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (m n B : ℕ) :
    IsOpen (GoodParams f m n B) ∧ Dense (GoodParams f m n B) := by
  classical
  let E := (Fin m → ℂ) × (Fin n → ℂ) × ℂ
  let sI := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ≠ 0)
  let S₁ := ⋂ s ∈ sI, {p : E | f ((s : ℂ) * p.2.2) ≠ 0}
  have hS₁ : IsOpen S₁ ∧ Dense S₁ := isOpen_dense_biInter sI _ fun s hs ↦ by
    have hs0 : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_filter.mp hs).2
    refine isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun p : E ↦ (s : ℂ) * p.2.2) (continuous_const.mul continuous_snd.snd)
      ((0 : Fin m → ℂ), (0 : Fin n → ℂ), (s : ℂ)⁻¹) fun p t ↦ ?_
    change (s : ℂ) * (p.2.2 + t * (s : ℂ)⁻¹) = (s : ℂ) * p.2.2 + t
    rw [mul_add, ← mul_assoc, mul_comm (s : ℂ) t, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
  let sM := (Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 ≠ ij.2) ×ˢ
    Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S₂ := ⋂ p ∈ sM, {q : E | f (q.1 p.1.1 - q.1 p.1.2 + (p.2 : ℂ) * q.2.2) ≠ 0}
  have hS₂ : IsOpen S₂ ∧ Dense S₂ := isOpen_dense_biInter sM _ fun p hp ↦ by
    have hij : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    refine isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun q : E ↦ q.1 p.1.1 - q.1 p.1.2 + (p.2 : ℂ) * q.2.2)
      ((((continuous_apply p.1.1).comp continuous_fst).sub
        ((continuous_apply p.1.2).comp continuous_fst)).add
        (continuous_const.mul continuous_snd.snd))
      (Function.update (0 : Fin m → ℂ) p.1.1 1, (0 : Fin n → ℂ), (0 : ℂ)) fun q t ↦ ?_
    change (q.1 p.1.1 + t * Function.update (0 : Fin m → ℂ) p.1.1 1 p.1.1) -
        (q.1 p.1.2 + t * Function.update (0 : Fin m → ℂ) p.1.1 1 p.1.2) +
        (p.2 : ℂ) * (q.2.2 + t * 0) =
      q.1 p.1.1 - q.1 p.1.2 + (p.2 : ℂ) * q.2.2 + t
    rw [Function.update_self, Function.update_of_ne hij.symm]
    simp; ring
  let sN := (Finset.univ.filter fun kl : Fin n × Fin n ↦ kl.1 ≠ kl.2) ×ˢ
    Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S₃ := ⋂ p ∈ sN, {q : E | f (q.2.1 p.1.1 - q.2.1 p.1.2 + (p.2 : ℂ) * q.2.2) ≠ 0}
  have hS₃ : IsOpen S₃ ∧ Dense S₃ := isOpen_dense_biInter sN _ fun p hp ↦ by
    have hkl : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    refine isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun q : E ↦ q.2.1 p.1.1 - q.2.1 p.1.2 + (p.2 : ℂ) * q.2.2)
      ((((continuous_apply p.1.1).comp continuous_snd.fst).sub
        ((continuous_apply p.1.2).comp continuous_snd.fst)).add
        (continuous_const.mul continuous_snd.snd))
      ((0 : Fin m → ℂ), Function.update (0 : Fin n → ℂ) p.1.1 1, (0 : ℂ)) fun q t ↦ ?_
    change (q.2.1 p.1.1 + t * Function.update (0 : Fin n → ℂ) p.1.1 1 p.1.1) -
        (q.2.1 p.1.2 + t * Function.update (0 : Fin n → ℂ) p.1.1 1 p.1.2) +
        (p.2 : ℂ) * (q.2.2 + t * 0) =
      q.2.1 p.1.1 - q.2.1 p.1.2 + (p.2 : ℂ) * q.2.2 + t
    rw [Function.update_self, Function.update_of_ne hkl.symm]
    simp; ring
  let sC := (Finset.univ : Finset (Fin m × Fin n)) ×ˢ Finset.range (B + 1)
  let S₄ := ⋂ p ∈ sC, {q : E | f (q.1 p.1.1 + q.2.1 p.1.2 + (p.2 : ℂ) * q.2.2) ≠ 0}
  have hS₄ : IsOpen S₄ ∧ Dense S₄ := isOpen_dense_biInter sC _ fun p _ ↦ by
    refine isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun q : E ↦ q.1 p.1.1 + q.2.1 p.1.2 + (p.2 : ℂ) * q.2.2)
      ((((continuous_apply p.1.1).comp continuous_fst).add
        ((continuous_apply p.1.2).comp continuous_snd.fst)).add
        (continuous_const.mul continuous_snd.snd))
      (Function.update (0 : Fin m → ℂ) p.1.1 1, (0 : Fin n → ℂ), (0 : ℂ)) fun q t ↦ ?_
    change (q.1 p.1.1 + t * Function.update (0 : Fin m → ℂ) p.1.1 1 p.1.1) +
        (q.2.1 p.1.2 + t * 0) + (p.2 : ℂ) * (q.2.2 + t * 0) =
      q.1 p.1.1 + q.2.1 p.1.2 + (p.2 : ℂ) * q.2.2 + t
    rw [Function.update_self]
    simp; ring
  have hset : GoodParams f m n B = S₁ ∩ S₂ ∩ S₃ ∩ S₄ := by
    ext p
    simp only [GoodParams, Set.mem_ofPred_eq, Set.mem_inter_iff, S₁, S₂, S₃, S₄,
      Set.mem_iInter, sI, sM, sN, sC, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and, and_imp]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨fun s hs _ hs0 ↦ h1 s hs0 (by omega),
        fun ⟨⟨i, j⟩, s⟩ hij hs1 hs2 ↦ h2 i j hij s (by omega)⟩,
        fun ⟨⟨k, l⟩, s⟩ hkl hs1 hs2 ↦ h3 k l hkl s (by omega)⟩,
        fun ⟨⟨i, k⟩, s⟩ hs ↦ h4 i k s (Nat.lt_succ_iff.mp hs)⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨fun s hs0 hs ↦ h1 s (by omega) (by omega) hs0,
        fun i j hij s hs ↦ h2 ⟨⟨i, j⟩, s⟩ hij (by omega) (by omega),
        fun k l hkl s hs ↦ h3 ⟨⟨k, l⟩, s⟩ hkl (by omega) (by omega),
        fun i k s hs ↦ h4 ⟨⟨i, k⟩, s⟩ (Nat.lt_succ_iff.mpr hs)⟩
  rw [hset]
  exact ⟨((hS₁.1.inter hS₂.1).inter hS₃.1).inter hS₄.1,
    ((hS₁.2.inter_of_isOpen_left hS₂.2 hS₁.1).inter_of_isOpen_left hS₃.2
      (hS₁.1.inter hS₂.1)).inter_of_isOpen_left hS₄.2
      ((hS₁.1.inter hS₂.1).inter hS₃.1)⟩

/-- Given a nonzero entire function $f$, any $y : \mathrm{Fin}\,n \to \mathbb{C}$,
$\delta \in \mathbb{C}$, and $r \in \mathbb{N}$, there exists $c \in \mathbb{C}$ avoiding all
zeros $c + y_k + s \delta = 0$ with $s < r$. -/
theorem exists_avoiding_shift {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) {n : ℕ} (y : Fin n → ℂ) (δ : ℂ) (r : ℕ) :
    ∃ c : ℂ, ∀ k : Fin n, ∀ s < r, f (c + y k + (s : ℂ) * δ) ≠ 0 := by
  let sP := (Finset.univ : Finset (Fin n)) ×ˢ Finset.range r
  let S := ⋂ ks ∈ sP, {c : ℂ | f (c + y ks.1 + (ks.2 : ℂ) * δ) ≠ 0}
  have hS : IsOpen S ∧ Dense S := isOpen_dense_biInter sP _ fun ks _ ↦
    isOpen_dense_ne_zero_comp_shift hf_diff hf_ne
      (L := fun c : ℂ ↦ c + y ks.1 + (ks.2 : ℂ) * δ)
      ((continuous_id.add continuous_const).add continuous_const) (1 : ℂ) fun p t ↦ by
        simp; ring
  obtain ⟨c, hc⟩ := hS.2.nonempty
  refine ⟨c, fun k s hs ↦ ?_⟩
  have hmem := Set.mem_iInter.mp hc (k, s)
  simp only [Set.mem_iInter, sP, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    true_and, Set.mem_ofPred_eq] at hmem
  exact hmem hs

end GenericLocus

/-! ### 2. Paired shifted-factorial sums and zero-counting lemmas -/

section ThetaPairSum

private noncomputable def thetaPairSum (f : ℂ → ℂ) {m : ℕ} (r : ℕ) (δ : ℂ)
    (C : (Fin m → ℕ) → ℂ) (p q : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
    C μ * ∏ i : Fin m, thetaShiftFac f (p i + z) δ (μ i) * thetaShiftFac f (q i - z) δ (μ i)

private lemma kajiharaNoumiSum_split_one (f : ℂ → ℂ) {m n : ℕ} (r : ℕ)
    (x a : Fin m → ℂ) (y b : Fin n → ℂ) (δ : ℂ)
    (i₀ : Fin m) (k₀ : Fin n) (c₁ c₂ : ℂ) :
    ∃ (C : (Fin m → ℕ) → ℂ),
      ∀ z : ℂ,
        kajiharaNoumiSum f r x (Function.update a i₀ (c₁ + z)) y
            (Function.update b k₀ (c₂ + z)) δ =
          thetaPairSum f r δ C (fun i ↦ x i - x i₀ + c₁) (fun i ↦ x i + y k₀ - c₂) z := by
  classical
  let C : (Fin m → ℕ) → ℂ := fun μ ↦
    (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
      (∏ i : Fin m, (thetaShiftFac f (x i - x i₀ + δ) δ (μ i))⁻¹ *
        ∏ j ∈ Finset.univ.erase i₀,
          thetaShiftFac f (x i - x j + a j) δ (μ i) / thetaShiftFac f (x i - x j + δ) δ (μ i)) *
      (∏ i : Fin m, (thetaShiftFac f (x i + y k₀) δ (μ i))⁻¹ *
        ∏ k ∈ Finset.univ.erase k₀,
          thetaShiftFac f (x i + y k - b k) δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i))
  refine ⟨C, fun z ↦ ?_⟩
  rw [kajiharaNoumiSum_def, thetaPairSum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [kajiharaNoumiTerm_def]
  dsimp only [C]
  have hJ (i : Fin m) :
      (∏ j : Fin m, thetaShiftFac f (x i - x j + Function.update a i₀ (c₁ + z) j) δ (μ i) /
        thetaShiftFac f (x i - x j + δ) δ (μ i)) =
      thetaShiftFac f (x i - x i₀ + c₁ + z) δ (μ i) *
        ((thetaShiftFac f (x i - x i₀ + δ) δ (μ i))⁻¹ *
          ∏ j ∈ Finset.univ.erase i₀,
            thetaShiftFac f (x i - x j + a j) δ (μ i) /
              thetaShiftFac f (x i - x j + δ) δ (μ i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    have hrest : (∏ j ∈ Finset.univ.erase i₀,
        thetaShiftFac f (x i - x j + Function.update a i₀ (c₁ + z) j) δ (μ i) /
          thetaShiftFac f (x i - x j + δ) δ (μ i)) =
        ∏ j ∈ Finset.univ.erase i₀,
          thetaShiftFac f (x i - x j + a j) δ (μ i) /
            thetaShiftFac f (x i - x j + δ) δ (μ i) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, add_assoc (x i - x i₀) c₁ z, div_eq_mul_inv]; ring
  have hK (i : Fin m) :
      (∏ k : Fin n, thetaShiftFac f (x i + y k - Function.update b k₀ (c₂ + z) k) δ (μ i) /
        thetaShiftFac f (x i + y k) δ (μ i)) =
      thetaShiftFac f (x i + y k₀ - c₂ - z) δ (μ i) *
        ((thetaShiftFac f (x i + y k₀) δ (μ i))⁻¹ *
          ∏ k ∈ Finset.univ.erase k₀,
            thetaShiftFac f (x i + y k - b k) δ (μ i) /
              thetaShiftFac f (x i + y k) δ (μ i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), Function.update_self]
    have hrest : (∏ k ∈ Finset.univ.erase k₀,
        thetaShiftFac f (x i + y k - Function.update b k₀ (c₂ + z) k) δ (μ i) /
          thetaShiftFac f (x i + y k) δ (μ i)) =
        ∏ k ∈ Finset.univ.erase k₀,
          thetaShiftFac f (x i + y k - b k) δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest, sub_add_eq_sub_sub, div_eq_mul_inv]; ring
  simp_rw [hJ, hK, Finset.prod_mul_distrib]
  ring

private lemma kajiharaNoumiSum_split_two_b (f : ℂ → ℂ) {m n : ℕ} (r : ℕ)
    (x a : Fin m → ℂ) (y b : Fin n → ℂ) (δ : ℂ)
    {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) (D₁ : ℂ) :
    ∃ (C : (Fin m → ℕ) → ℂ),
      ∀ z : ℂ,
        kajiharaNoumiSum f r x a y
            (Function.update (Function.update b k₀ z) k₁ (D₁ - z)) δ =
          thetaPairSum f r δ C (fun i ↦ x i + y k₁ - D₁) (fun i ↦ x i + y k₀) z := by
  classical
  let sRest := (Finset.univ.erase k₁).erase k₀
  let C : (Fin m → ℕ) → ℂ := fun μ ↦
    (diffProd f (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd f x) *
      (∏ i : Fin m, ∏ j : Fin m,
        thetaShiftFac f (x i - x j + a j) δ (μ i) / thetaShiftFac f (x i - x j + δ) δ (μ i)) *
      (∏ i : Fin m, (thetaShiftFac f (x i + y k₁) δ (μ i))⁻¹ *
        (thetaShiftFac f (x i + y k₀) δ (μ i))⁻¹ *
        ∏ k ∈ sRest,
          thetaShiftFac f (x i + y k - b k) δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i))
  refine ⟨C, fun z ↦ ?_⟩
  rw [kajiharaNoumiSum_def, thetaPairSum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [kajiharaNoumiTerm_def]
  dsimp only [C]
  have hK (i : Fin m) :
      (∏ k : Fin n,
        thetaShiftFac f (x i + y k - Function.update (Function.update b k₀ z) k₁ (D₁ - z) k)
            δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i)) =
      thetaShiftFac f (x i + y k₁ - D₁ + z) δ (μ i) *
        thetaShiftFac f (x i + y k₀ - z) δ (μ i) *
        ((thetaShiftFac f (x i + y k₁) δ (μ i))⁻¹ *
          (thetaShiftFac f (x i + y k₀) δ (μ i))⁻¹ *
          ∏ k ∈ sRest,
            thetaShiftFac f (x i + y k - b k) δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁), Function.update_self]
    rw [← Finset.mul_prod_erase (Finset.univ.erase k₁) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₀⟩),
      Function.update_of_ne hne, Function.update_self]
    have hrest : (∏ k ∈ sRest,
        thetaShiftFac f (x i + y k - Function.update (Function.update b k₀ z) k₁ (D₁ - z) k)
            δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i)) =
        ∏ k ∈ sRest,
          thetaShiftFac f (x i + y k - b k) δ (μ i) / thetaShiftFac f (x i + y k) δ (μ i) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hk0 : k ≠ k₀ := Finset.ne_of_mem_erase hk
        have hk1 : k ≠ k₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [Function.update_of_ne hk1, Function.update_of_ne hk0]
    rw [hrest, show x i + y k₁ - (D₁ - z) = x i + y k₁ - D₁ + z by ring,
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hK, Finset.prod_mul_distrib]
  ring

private lemma kajiharaNoumiSum_split_two_a (f : ℂ → ℂ) {m n : ℕ} (r : ℕ)
    (y b : Fin n → ℂ) (x a : Fin m → ℂ) (δ : ℂ)
    {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) (D₁ : ℂ) :
    ∃ (C : (Fin n → ℕ) → ℂ),
      ∀ z : ℂ,
        kajiharaNoumiSum f r y
            (Function.update (Function.update b k₀ z) k₁ (D₁ - z)) x a δ =
          thetaPairSum f r δ C (fun k ↦ y k - y k₀) (fun k ↦ y k - y k₁ + D₁) z := by
  classical
  let sRest := (Finset.univ.erase k₀).erase k₁
  let C : (Fin n → ℕ) → ℂ := fun ν ↦
    (diffProd f (fun k ↦ y k + (ν k : ℂ) * δ) / diffProd f y) *
      (∏ k : Fin n, (thetaShiftFac f (y k - y k₀ + δ) δ (ν k))⁻¹ *
        (thetaShiftFac f (y k - y k₁ + δ) δ (ν k))⁻¹ *
        ∏ l ∈ sRest,
          thetaShiftFac f (y k - y l + b l) δ (ν k) / thetaShiftFac f (y k - y l + δ) δ (ν k)) *
      (∏ k : Fin n, ∏ i : Fin m,
        thetaShiftFac f (y k + x i - a i) δ (ν k) / thetaShiftFac f (y k + x i) δ (ν k))
  refine ⟨C, fun z ↦ ?_⟩
  rw [kajiharaNoumiSum_def, thetaPairSum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [kajiharaNoumiTerm_def]
  dsimp only [C]
  have hL (k : Fin n) :
      (∏ l : Fin n,
        thetaShiftFac f (y k - y l + Function.update (Function.update b k₀ z) k₁ (D₁ - z) l)
            δ (ν k) / thetaShiftFac f (y k - y l + δ) δ (ν k)) =
      thetaShiftFac f (y k - y k₀ + z) δ (ν k) *
        thetaShiftFac f (y k - y k₁ + D₁ - z) δ (ν k) *
        ((thetaShiftFac f (y k - y k₀ + δ) δ (ν k))⁻¹ *
          (thetaShiftFac f (y k - y k₁ + δ) δ (ν k))⁻¹ *
          ∏ l ∈ sRest,
            thetaShiftFac f (y k - y l + b l) δ (ν k) /
              thetaShiftFac f (y k - y l + δ) δ (ν k)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      Function.update_of_ne hne, Function.update_self]
    rw [← Finset.mul_prod_erase (Finset.univ.erase k₀) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩),
      Function.update_self]
    have hrest : (∏ l ∈ sRest,
        thetaShiftFac f (y k - y l + Function.update (Function.update b k₀ z) k₁ (D₁ - z) l)
            δ (ν k) / thetaShiftFac f (y k - y l + δ) δ (ν k)) =
        ∏ l ∈ sRest,
          thetaShiftFac f (y k - y l + b l) δ (ν k) / thetaShiftFac f (y k - y l + δ) δ (ν k) :=
      Finset.prod_congr rfl fun l hl ↦ by
        have hl1 : l ≠ k₁ := Finset.ne_of_mem_erase hl
        have hl0 : l ≠ k₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        rw [Function.update_of_ne hl1, Function.update_of_ne hl0]
    rw [hrest, show y k - y k₁ + (D₁ - z) = y k - y k₁ + D₁ - z by ring,
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hL, Finset.prod_mul_distrib]
  ring

private lemma thetaPairSum_sub_eq_zero_of_jacobiOddTheta (τ : ℍ) (r : ℕ) (δ D z₀ : ℂ)
    {m₁ m₂ : ℕ} (C₁ : (Fin m₁ → ℕ) → ℂ) (C₂ : (Fin m₂ → ℕ) → ℂ)
    (p₁ q₁ : Fin m₁ → ℂ) (p₂ q₂ : Fin m₂ → ℂ)
    (hpq₁ : ∀ i, p₁ i - q₁ i = D) (hpq₂ : ∀ k, p₂ k - q₂ k = D)
    (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ 2 * r → (s : ℂ) * δ ∉ τ.periodPair.lattice)
    (hvan : ∀ s : ℕ, s ≤ 2 * r →
      thetaPairSum τ.jacobiOddTheta r δ C₁ p₁ q₁ (z₀ - (s : ℂ) * δ) =
        thetaPairSum τ.jacobiOddTheta r δ C₂ p₂ q₂ (z₀ - (s : ℂ) * δ)) :
    ∀ z : ℂ, thetaPairSum τ.jacobiOddTheta r δ C₁ p₁ q₁ z =
      thetaPairSum τ.jacobiOddTheta r δ C₂ p₂ q₂ z := by
  let F : ℂ → ℂ := fun z ↦
    thetaPairSum τ.jacobiOddTheta r δ C₁ p₁ q₁ z -
      thetaPairSum τ.jacobiOddTheta r δ C₂ p₂ q₂ z
  have hdiff_sum : ∀ {m : ℕ} (C : (Fin m → ℕ) → ℂ) (p q : Fin m → ℂ),
      Differentiable ℂ (thetaPairSum τ.jacobiOddTheta r δ C p q) := fun {m} C p q ↦ by
    refine Differentiable.fun_sum fun μ _ ↦ Differentiable.const_mul ?_ _
    refine Differentiable.fun_finsetProd fun i _ ↦ Differentiable.mul ?_ ?_
    · simp_rw [thetaShiftFac_def]
      exact Differentiable.fun_finsetProd fun s _ ↦
        (UpperHalfPlane.differentiable_jacobiOddTheta τ).comp (by fun_prop)
    · simp_rw [thetaShiftFac_def]
      exact Differentiable.fun_finsetProd fun s _ ↦
        (UpperHalfPlane.differentiable_jacobiOddTheta τ).comp (by fun_prop)
  have hper1_sum : ∀ {m : ℕ} (C : (Fin m → ℕ) → ℂ) (p q : Fin m → ℂ) (z : ℂ),
      thetaPairSum τ.jacobiOddTheta r δ C p q (z + 1) =
        thetaPairSum τ.jacobiOddTheta r δ C p q z := fun {m} C p q z ↦ by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : thetaShiftFac τ.jacobiOddTheta (p i + (z + 1)) δ (μ i) =
        (-1 : ℂ) ^ (μ i) * thetaShiftFac τ.jacobiOddTheta (p i + z) δ (μ i) := by
      simp only [thetaShiftFac_def]
      have hfac (s : ℕ) : τ.jacobiOddTheta (p i + (z + 1) + (s : ℂ) * δ) =
          -τ.jacobiOddTheta (p i + z + (s : ℂ) * δ) := by
        rw [show p i + (z + 1) + (s : ℂ) * δ = (p i + z + (s : ℂ) * δ) + 1 by ring,
          UpperHalfPlane.jacobiOddTheta_add_one]
      simp_rw [hfac, Finset.prod_neg, Finset.card_range]
    have h2 : thetaShiftFac τ.jacobiOddTheta (q i - (z + 1)) δ (μ i) =
        (-1 : ℂ) ^ (μ i) * thetaShiftFac τ.jacobiOddTheta (q i - z) δ (μ i) := by
      simp only [thetaShiftFac_def]
      have hfac (s : ℕ) : τ.jacobiOddTheta (q i - (z + 1) + (s : ℂ) * δ) =
          -τ.jacobiOddTheta (q i - z + (s : ℂ) * δ) := by
        have h := UpperHalfPlane.jacobiOddTheta_add_one τ (q i - z - 1 + (s : ℂ) * δ)
        rw [show q i - z - 1 + (s : ℂ) * δ + 1 = q i - z + (s : ℂ) * δ by ring,
          show q i - z - 1 + (s : ℂ) * δ = q i - (z + 1) + (s : ℂ) * δ by ring] at h
        rw [h, neg_neg]
      simp_rw [hfac, Finset.prod_neg, Finset.card_range]
    rw [h1, h2]
    have hm1 : ((-1 : ℂ) ^ (μ i)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ℂ) ^ (μ i) * thetaShiftFac τ.jacobiOddTheta (p i + z) δ (μ i)) *
          ((-1 : ℂ) ^ (μ i) * thetaShiftFac τ.jacobiOddTheta (q i - z) δ (μ i))
        = ((-1 : ℂ) ^ (μ i)) ^ 2 *
            (thetaShiftFac τ.jacobiOddTheta (p i + z) δ (μ i) *
              thetaShiftFac τ.jacobiOddTheta (q i - z) δ (μ i)) := by ring
      _ = _ := by rw [hm1, one_mul]
  let c₀ : ℂ := Complex.exp (-2 * π * Complex.I * (r : ℂ) * (τ + D))
  have hperτ_sum : ∀ {m : ℕ} (C : (Fin m → ℕ) → ℂ) (p q : Fin m → ℂ)
      (hpq : ∀ i, p i - q i = D) (z : ℂ),
      thetaPairSum τ.jacobiOddTheta r δ C p q (z + τ) =
        c₀ * Complex.exp (-2 * π * Complex.I * ((2 * r : ℕ) : ℂ) * z) *
          thetaPairSum τ.jacobiOddTheta r δ C p q z := fun {m} C p q hpq z ↦ by
    rw [thetaPairSum, thetaPairSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hsum_μ : ∑ i : Fin m, μ i = r := (Finset.mem_piAntidiag.mp hμ).1
    have hpair (i : Fin m) :
        thetaShiftFac τ.jacobiOddTheta (p i + (z + τ)) δ (μ i) *
            thetaShiftFac τ.jacobiOddTheta (q i - (z + τ)) δ (μ i) =
          Complex.exp (-2 * π * Complex.I * (τ + D) - 4 * π * Complex.I * z) ^ (μ i) *
            (thetaShiftFac τ.jacobiOddTheta (p i + z) δ (μ i) *
              thetaShiftFac τ.jacobiOddTheta (q i - z) δ (μ i)) := by
      simp only [thetaShiftFac_def]
      have h1 : (∏ s ∈ Finset.range (μ i),
            τ.jacobiOddTheta (p i + (z + τ) + (s : ℂ) * δ)) =
          ∏ s ∈ Finset.range (μ i),
            (-Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * (p i + z + (s : ℂ) * δ)) *
              τ.jacobiOddTheta (p i + z + (s : ℂ) * δ)) := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [show p i + (z + (τ : ℂ)) + (s : ℂ) * δ = (p i + z + (s : ℂ) * δ) + τ by ring,
          UpperHalfPlane.jacobiOddTheta_add_tau]
      have h2 : (∏ s ∈ Finset.range (μ i),
            τ.jacobiOddTheta (q i - (z + τ) + (s : ℂ) * δ)) =
          ∏ s ∈ Finset.range (μ i),
            (-Complex.exp (-π * Complex.I * τ + 2 * π * Complex.I * (q i - z + (s : ℂ) * δ)) *
              τ.jacobiOddTheta (q i - z + (s : ℂ) * δ)) := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hsub : τ.jacobiOddTheta (q i - (z + (τ : ℂ)) + (s : ℂ) * δ) =
            -τ.jacobiOddTheta (-(q i - z + (s : ℂ) * δ) + τ) := by
          rw [show q i - (z + (τ : ℂ)) + (s : ℂ) * δ = -(-(q i - z + (s : ℂ) * δ) + τ) by ring,
            UpperHalfPlane.jacobiOddTheta_neg]
        rw [hsub, UpperHalfPlane.jacobiOddTheta_add_tau, UpperHalfPlane.jacobiOddTheta_neg]
        have hexp : -(-Complex.exp (-π * Complex.I * (τ : ℂ) -
              2 * π * Complex.I * -(q i - z + (s : ℂ) * δ)) *
              -τ.jacobiOddTheta (q i - z + (s : ℂ) * δ)) =
            -Complex.exp (-π * Complex.I * (τ : ℂ) +
              2 * π * Complex.I * (q i - z + (s : ℂ) * δ)) *
              τ.jacobiOddTheta (q i - z + (s : ℂ) * δ) := by
          rw [mul_neg, neg_neg, neg_mul, neg_mul (Complex.exp _)]
          congr 3; ring
        exact hexp
      rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hmult : (∏ s ∈ Finset.range (μ i),
            -Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * (p i + z + (s : ℂ) * δ))) *
          (∏ s ∈ Finset.range (μ i),
            -Complex.exp (-π * Complex.I * τ + 2 * π * Complex.I * (q i - z + (s : ℂ) * δ))) =
          Complex.exp (-2 * π * Complex.I * (τ + D) - 4 * π * Complex.I * z) ^ (μ i) := by
        rw [← Finset.prod_mul_distrib]
        have hterm (s : ℕ) :
            (-Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * (p i + z + (s : ℂ) * δ))) *
              (-Complex.exp (-π * Complex.I * τ + 2 * π * Complex.I * (q i - z + (s : ℂ) * δ))) =
              Complex.exp (-2 * π * Complex.I * (τ + D) - 4 * π * Complex.I * z) := by
          rw [neg_mul_neg, ← Complex.exp_add]
          congr 1
          rw [← hpq i]
          ring
        simp_rw [hterm, Finset.prod_const, Finset.card_range]
      linear_combination (∏ s ∈ Finset.range (μ i), τ.jacobiOddTheta (p i + z + (s : ℂ) * δ)) *
        (∏ s ∈ Finset.range (μ i), τ.jacobiOddTheta (q i - z + (s : ℂ) * δ)) * hmult
    simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_μ]
    have hpow : Complex.exp (-2 * π * Complex.I * (τ + D) - 4 * π * Complex.I * z) ^ r =
        c₀ * Complex.exp (-2 * π * Complex.I * ((2 * r : ℕ) : ℂ) * z) := by
      rw [← Complex.exp_natCast_mul]
      dsimp only [c₀]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hpow]; ring
  have hF0 : ∀ z : ℂ, F z = 0 := by
    refine τ.eq_zero_of_quasiPeriodic_of_vanishes (d := 2 * r)
      ((hdiff_sum C₁ p₁ q₁).sub (hdiff_sum C₂ p₂ q₂))
      (ε := 1) (c₀ := c₀) (by norm_num)
      (fun z ↦ by dsimp only [F]; rw [hper1_sum C₁ p₁ q₁ z, hper1_sum C₂ p₂ q₂ z, one_mul])
      (Complex.exp_ne_zero _)
      (fun z ↦ by
        dsimp only [F]
        rw [hperτ_sum C₁ p₁ q₁ hpq₁ z, hperτ_sum C₂ p₂ q₂ hpq₂ z]
        ring)
      ⟨fun s ↦ z₀ - (s.val : ℂ) * δ,
        fun s ↦ sub_eq_zero.mpr (hvan s.val (Nat.le_of_lt_succ s.isLt)), fun j k hjk ↦ ?_⟩
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hdiff : (z₀ - (j.val : ℂ) * δ) - (z₀ - (k.val : ℂ) * δ) =
          ((k.val - j.val : ℕ) : ℂ) * δ := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [hdiff]
      exact hδ (k.val - j.val) (by omega) (by omega)
    · have hdiff : (z₀ - (j.val : ℂ) * δ) - (z₀ - (k.val : ℂ) * δ) =
          -(((j.val - k.val : ℕ) : ℂ) * δ) := by
        rw [Nat.cast_sub hgt.le]; ring
      rw [hdiff, τ.periodPair.lattice.neg_mem_iff]
      exact hδ (j.val - k.val) (by omega) (by omega)
  exact fun z ↦ sub_eq_zero.mp (hF0 z)

private lemma thetaPairSum_sub_eq_zero_of_sin (r : ℕ) (δ z₀ : ℂ)
    {m₁ m₂ : ℕ} (C₁ : (Fin m₁ → ℕ) → ℂ) (C₂ : (Fin m₂ → ℕ) → ℂ)
    (p₁ q₁ : Fin m₁ → ℂ) (p₂ q₂ : Fin m₂ → ℂ)
    (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ 2 * r → Complex.sin ((s : ℂ) * δ) ≠ 0)
    (hvan : ∀ s : ℕ, s ≤ 2 * r →
      thetaPairSum Complex.sin r δ C₁ p₁ q₁ (z₀ - (s : ℂ) * δ) =
        thetaPairSum Complex.sin r δ C₂ p₂ q₂ (z₀ - (s : ℂ) * δ)) :
    ∀ z : ℂ, thetaPairSum Complex.sin r δ C₁ p₁ q₁ z =
      thetaPairSum Complex.sin r δ C₂ p₂ q₂ z := by
  classical
  let pairPoly (a b : ℂ) (k : ℕ) : Polynomial ℂ :=
    ∏ s ∈ Finset.range k,
      (((Complex.I / 2 : ℂ) •
          (Polynomial.C (Complex.exp (-(a + (s : ℂ) * δ) * Complex.I)) -
            Polynomial.C (Complex.exp ((a + (s : ℂ) * δ) * Complex.I)) * Polynomial.X)) *
        ((Complex.I / 2 : ℂ) •
          (Polynomial.C (Complex.exp (-(b + (s : ℂ) * δ) * Complex.I)) * Polynomial.X -
            Polynomial.C (Complex.exp ((b + (s : ℂ) * δ) * Complex.I)))))
  have hpair_deg (a b : ℂ) (k : ℕ) : (pairPoly a b k).natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ s ∈ Finset.range k,
        (((Complex.I / 2 : ℂ) •
            (Polynomial.C (Complex.exp (-(a + (s : ℂ) * δ) * Complex.I)) -
              Polynomial.C (Complex.exp ((a + (s : ℂ) * δ) * Complex.I)) * Polynomial.X)) *
          ((Complex.I / 2 : ℂ) •
            (Polynomial.C (Complex.exp (-(b + (s : ℂ) * δ) * Complex.I)) * Polynomial.X -
              Polynomial.C (Complex.exp ((b + (s : ℂ) * δ) * Complex.I))))).natDegree ≤ 2 := by
      intro s _
      refine (Polynomial.natDegree_mul_le).trans ?_
      have d1 : ((Complex.I / 2 : ℂ) •
          (Polynomial.C (Complex.exp (-(a + (s : ℂ) * δ) * Complex.I)) -
            Polynomial.C (Complex.exp ((a + (s : ℂ) * δ) * Complex.I)) * Polynomial.X)).natDegree ≤
          1 := by
        refine (Polynomial.natDegree_smul_le _ _).trans ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
        exact (Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le
      have d2 : ((Complex.I / 2 : ℂ) •
          (Polynomial.C (Complex.exp (-(b + (s : ℂ) * δ) * Complex.I)) * Polynomial.X -
            Polynomial.C (Complex.exp ((b + (s : ℂ) * δ) * Complex.I)))).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_smul_le _ _).trans ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_le, max_eq_left]
        exact (Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le
      omega
    calc ∑ s ∈ Finset.range k, _ ≤ ∑ _ ∈ Finset.range k, 2 := Finset.sum_le_sum hle
      _ = 2 * k := by simp [mul_comm]
  have hpair_eval (a b z : ℂ) (k : ℕ) :
      (pairPoly a b k).eval (Complex.exp (2 * Complex.I * z)) =
        Complex.exp (2 * (k : ℂ) * Complex.I * z) *
          (thetaShiftFac Complex.sin (a + z) δ k * thetaShiftFac Complex.sin (b - z) δ k) := by
    simp only [pairPoly, thetaShiftFac_def, Polynomial.eval_prod]
    have hterm (s : ℕ) :
        (((Complex.I / 2 : ℂ) •
            (Polynomial.C (Complex.exp (-(a + (s : ℂ) * δ) * Complex.I)) -
              Polynomial.C (Complex.exp ((a + (s : ℂ) * δ) * Complex.I)) * Polynomial.X)) *
          ((Complex.I / 2 : ℂ) •
            (Polynomial.C (Complex.exp (-(b + (s : ℂ) * δ) * Complex.I)) * Polynomial.X -
              Polynomial.C (Complex.exp ((b + (s : ℂ) * δ) * Complex.I))))).eval
            (Complex.exp (2 * Complex.I * z)) =
          Complex.exp (2 * Complex.I * z) *
            (Complex.sin (a + z + (s : ℂ) * δ) * Complex.sin (b - z + (s : ℂ) * δ)) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul, Complex.sin]
      have ha1 : Complex.exp (Complex.I * z) * Complex.exp (-(a + z + (s : ℂ) * δ) * Complex.I) =
          Complex.exp (-(a + (s : ℂ) * δ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have ha2 : Complex.exp (Complex.I * z) * Complex.exp ((a + z + (s : ℂ) * δ) * Complex.I) =
          Complex.exp ((a + (s : ℂ) * δ) * Complex.I) * Complex.exp (2 * Complex.I * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have hb1 : Complex.exp (Complex.I * z) * Complex.exp (-(b - z + (s : ℂ) * δ) * Complex.I) =
          Complex.exp (-(b + (s : ℂ) * δ) * Complex.I) * Complex.exp (2 * Complex.I * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have hb2 : Complex.exp (Complex.I * z) * Complex.exp ((b - z + (s : ℂ) * δ) * Complex.I) =
          Complex.exp ((b + (s : ℂ) * δ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2z : Complex.exp (2 * Complex.I * z) =
          Complex.exp (Complex.I * z) * Complex.exp (Complex.I * z) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc (Complex.I / 2 * (Complex.exp (-(a + ↑s * δ) * Complex.I) -
              Complex.exp ((a + ↑s * δ) * Complex.I) * Complex.exp (2 * Complex.I * z))) *
            (Complex.I / 2 * (Complex.exp (-(b + ↑s * δ) * Complex.I) *
                Complex.exp (2 * Complex.I * z) -
              Complex.exp ((b + ↑s * δ) * Complex.I)))
          = (Complex.I / 2 * (Complex.exp (Complex.I * z) *
              Complex.exp (-(a + z + ↑s * δ) * Complex.I) -
              Complex.exp (Complex.I * z) * Complex.exp ((a + z + ↑s * δ) * Complex.I))) *
            (Complex.I / 2 * (Complex.exp (Complex.I * z) *
              Complex.exp (-(b - z + ↑s * δ) * Complex.I) -
              Complex.exp (Complex.I * z) * Complex.exp ((b - z + ↑s * δ) * Complex.I))) := by
              rw [ha1, ha2, hb1, hb2]
        _ = (Complex.exp (Complex.I * z) * Complex.exp (Complex.I * z)) *
              ((Complex.exp (-(a + z + ↑s * δ) * Complex.I) -
                Complex.exp ((a + z + ↑s * δ) * Complex.I)) * Complex.I / 2 *
               ((Complex.exp (-(b - z + ↑s * δ) * Complex.I) -
                Complex.exp ((b - z + ↑s * δ) * Complex.I)) * Complex.I / 2)) := by ring
        _ = _ := by rw [← h2z]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Complex.exp_natCast_mul]
    congr 1
    congr 1; ring
  have hsum_poly : ∀ {m : ℕ} (C : (Fin m → ℕ) → ℂ) (p q : Fin m → ℂ),
      ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * r ∧
        ∀ z : ℂ, P.eval (Complex.exp (2 * Complex.I * z)) =
          Complex.exp (2 * (r : ℂ) * Complex.I * z) * thetaPairSum Complex.sin r δ C p q z := by
    intro m C p q
    refine ⟨∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
        Polynomial.C (C μ) * ∏ i : Fin m, pairPoly (p i) (q i) (μ i), ?_, fun z ↦ ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun μ hμ ↦ ?_⟩
      have hsum_μ : ∑ i : Fin m, μ i = r := (Finset.mem_piAntidiag.mp hμ).1
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin m, (pairPoly (p i) (q i) (μ i)).natDegree
          ≤ ∑ i : Fin m, 2 * μ i := Finset.sum_le_sum fun i _ ↦ hpair_deg (p i) (q i) (μ i)
        _ = 2 * ∑ i : Fin m, μ i := (Finset.mul_sum _ _ _).symm
        _ = 2 * r := by rw [hsum_μ]
    · let φ := Polynomial.evalRingHom (Complex.exp (2 * Complex.I * z))
      change φ (∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
          Polynomial.C (C μ) * ∏ i : Fin m, pairPoly (p i) (q i) (μ i)) = _
      rw [map_sum, thetaPairSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hsum_μ : ∑ i : Fin m, μ i = r := (Finset.mem_piAntidiag.mp hμ).1
      rw [map_mul, map_prod]
      have hC_eval : φ (Polynomial.C (C μ)) = C μ := Polynomial.eval_C
      have hprod_eval : (∏ i : Fin m, φ (pairPoly (p i) (q i) (μ i))) =
          ∏ i : Fin m, Complex.exp (2 * (μ i : ℂ) * Complex.I * z) *
            (thetaShiftFac Complex.sin (p i + z) δ (μ i) *
              thetaShiftFac Complex.sin (q i - z) δ (μ i)) :=
        Finset.prod_congr rfl fun i _ ↦ hpair_eval (p i) (q i) z (μ i)
      rw [hC_eval, hprod_eval, Finset.prod_mul_distrib, ← Complex.exp_sum]
      have hexp : (∑ i : Fin m, 2 * (μ i : ℂ) * Complex.I * z) =
          2 * (r : ℂ) * Complex.I * z := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        have hsum_c : (∑ i : Fin m, (μ i : ℂ)) = (r : ℂ) := by exact_mod_cast hsum_μ
        rw [hsum_c]
      rw [hexp]; ring
  obtain ⟨P₁, hdeg₁, heval₁⟩ := hsum_poly C₁ p₁ q₁
  obtain ⟨P₂, hdeg₂, heval₂⟩ := hsum_poly C₂ p₂ q₂
  let P := P₁ - P₂
  have hdeg : P.natDegree < Fintype.card (Fin (2 * r + 1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg₁ hdeg₂))
      (Nat.lt_succ_self _)
  let pts : Fin (2 * r + 1) → ℂ := fun s ↦ Complex.exp (2 * Complex.I * (z₀ - (s.val : ℂ) * δ))
  have hinj : Function.Injective pts := fun j k hjk ↦ by
    by_contra hne
    have hdiff_ne : ∀ (a b : Fin (2 * r + 1)), a < b →
        Complex.exp (2 * Complex.I * (z₀ - (a.val : ℂ) * δ)) =
          Complex.exp (2 * Complex.I * (z₀ - (b.val : ℂ) * δ)) → False := fun a b hab heq ↦ by
      have h1 : Complex.exp (2 * Complex.I * (((b.val - a.val : ℕ) : ℂ) * δ)) = 1 := by
        have hmul := congrArg (· * Complex.exp (-2 * Complex.I * (z₀ - (b.val : ℂ) * δ))) heq
        rw [← Complex.exp_add, ← Complex.exp_add] at hmul
        rwa [show 2 * Complex.I * (z₀ - (a.val : ℂ) * δ) +
            -2 * Complex.I * (z₀ - (b.val : ℂ) * δ) =
            2 * Complex.I * (((b.val - a.val : ℕ) : ℂ) * δ) by
              rw [Nat.cast_sub hab.le]; ring,
          show 2 * Complex.I * (z₀ - (b.val : ℂ) * δ) +
            -2 * Complex.I * (z₀ - (b.val : ℂ) * δ) = 0 by ring, Complex.exp_zero] at hmul
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hsin0 : Complex.sin (((b.val - a.val : ℕ) : ℂ) * δ) = 0 := by
        rw [Complex.sin_eq_zero_iff]
        refine ⟨n, ?_⟩
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        apply mul_left_cancel₀ h2I
        calc 2 * Complex.I * (((b.val - a.val : ℕ) : ℂ) * δ) = n * (2 * π * Complex.I) := hn
          _ = 2 * Complex.I * (n * π) := by ring
      exact hδ (b.val - a.val) (by omega) (by omega) hsin0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdiff_ne j k hlt hjk
    · exact hdiff_ne k j hgt hjk.symm
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj (fun s ↦ by
    dsimp only [P, pts]
    rw [Polynomial.eval_sub, heval₁, heval₂, hvan s.val (Nat.le_of_lt_succ s.isLt), sub_self]) hdeg
  intro z
  have hz := congrArg (Polynomial.eval (Complex.exp (2 * Complex.I * z))) hP0
  dsimp only [P] at hz
  rw [Polynomial.eval_sub, Polynomial.eval_zero, heval₁, heval₂, sub_eq_zero] at hz
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hz

private lemma thetaPairSum_sub_eq_zero_of_id (r : ℕ) (δ z₀ : ℂ)
    {m₁ m₂ : ℕ} (C₁ : (Fin m₁ → ℕ) → ℂ) (C₂ : (Fin m₂ → ℕ) → ℂ)
    (p₁ q₁ : Fin m₁ → ℂ) (p₂ q₂ : Fin m₂ → ℂ)
    (hδ : ∀ s : ℕ, 1 ≤ s → s ≤ 2 * r → (s : ℂ) * δ ≠ 0)
    (hvan : ∀ s : ℕ, s ≤ 2 * r →
      thetaPairSum id r δ C₁ p₁ q₁ (z₀ - (s : ℂ) * δ) =
        thetaPairSum id r δ C₂ p₂ q₂ (z₀ - (s : ℂ) * δ)) :
    ∀ z : ℂ, thetaPairSum id r δ C₁ p₁ q₁ z = thetaPairSum id r δ C₂ p₂ q₂ z := by
  classical
  let pairPoly (a b : ℂ) (k : ℕ) : Polynomial ℂ :=
    ∏ s ∈ Finset.range k,
      ((Polynomial.X + Polynomial.C (a + (s : ℂ) * δ)) *
        (Polynomial.C (b + (s : ℂ) * δ) - Polynomial.X))
  have hpair_deg (a b : ℂ) (k : ℕ) : (pairPoly a b k).natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ s ∈ Finset.range k,
        ((Polynomial.X + Polynomial.C (a + (s : ℂ) * δ)) *
          (Polynomial.C (b + (s : ℂ) * δ) - Polynomial.X)).natDegree ≤ 2 := by
      intro s _
      refine (Polynomial.natDegree_mul_le).trans ?_
      have d1 : (Polynomial.X + Polynomial.C (a + (s : ℂ) * δ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by
          simp only [Polynomial.natDegree_X, Polynomial.natDegree_C]
          norm_num)
      have d2 : (Polynomial.C (b + (s : ℂ) * δ) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by
          simp only [Polynomial.natDegree_C, Polynomial.natDegree_X]
          norm_num)
      omega
    calc ∑ s ∈ Finset.range k, _ ≤ ∑ _ ∈ Finset.range k, 2 := Finset.sum_le_sum hle
      _ = 2 * k := by simp [mul_comm]
  have hpair_eval (a b z : ℂ) (k : ℕ) :
      (pairPoly a b k).eval z =
        thetaShiftFac id (a + z) δ k * thetaShiftFac id (b - z) δ k := by
    let φ := Polynomial.evalRingHom z
    change φ (pairPoly a b k) = _
    simp only [pairPoly, thetaShiftFac_def, map_prod, map_mul, map_add, map_sub,
      Finset.prod_mul_distrib]
    congr 1 <;> refine Finset.prod_congr rfl fun s _ ↦ ?_
    · simp only [φ, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, id_eq]
      ring
    · simp only [φ, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, id_eq]
      ring
  have hsum_poly : ∀ {m : ℕ} (C : (Fin m → ℕ) → ℂ) (p q : Fin m → ℂ),
      ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * r ∧
        ∀ z : ℂ, P.eval z = thetaPairSum id r δ C p q z := by
    intro m C p q
    refine ⟨∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
        Polynomial.C (C μ) * ∏ i : Fin m, pairPoly (p i) (q i) (μ i), ?_, fun z ↦ ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun μ hμ ↦ ?_⟩
      have hsum_μ : ∑ i : Fin m, μ i = r := (Finset.mem_piAntidiag.mp hμ).1
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin m, (pairPoly (p i) (q i) (μ i)).natDegree
          ≤ ∑ i : Fin m, 2 * μ i := Finset.sum_le_sum fun i _ ↦ hpair_deg (p i) (q i) (μ i)
        _ = 2 * ∑ i : Fin m, μ i := (Finset.mul_sum _ _ _).symm
        _ = 2 * r := by rw [hsum_μ]
    · let φ := Polynomial.evalRingHom z
      change φ (∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag r,
          Polynomial.C (C μ) * ∏ i : Fin m, pairPoly (p i) (q i) (μ i)) = _
      rw [map_sum, thetaPairSum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [map_mul, map_prod]
      congr 1
      · exact Polynomial.eval_C
      · exact Finset.prod_congr rfl fun i _ ↦ hpair_eval (p i) (q i) z (μ i)
  obtain ⟨P₁, hdeg₁, heval₁⟩ := hsum_poly C₁ p₁ q₁
  obtain ⟨P₂, hdeg₂, heval₂⟩ := hsum_poly C₂ p₂ q₂
  let P := P₁ - P₂
  have hdeg : P.natDegree < Fintype.card (Fin (2 * r + 1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg₁ hdeg₂))
      (Nat.lt_succ_self _)
  let pts : Fin (2 * r + 1) → ℂ := fun s ↦ z₀ - (s.val : ℂ) * δ
  have hinj : Function.Injective pts := fun j k hjk ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : ((k.val - j.val : ℕ) : ℂ) * δ = 0 := by
        rw [Nat.cast_sub hlt.le]; dsimp only [pts] at hjk; linear_combination hjk
      exact hδ (k.val - j.val) (by omega) (by omega) h0
    · have h0 : ((j.val - k.val : ℕ) : ℂ) * δ = 0 := by
        rw [Nat.cast_sub hgt.le]; dsimp only [pts] at hjk; linear_combination -hjk
      exact hδ (j.val - k.val) (by omega) (by omega) h0
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj (fun s ↦ by
    dsimp only [P, pts]
    rw [Polynomial.eval_sub, heval₁, heval₂, hvan s.val (Nat.le_of_lt_succ s.isLt), sub_self]) hdeg
  intro z
  have hz := congrArg (Polynomial.eval z) hP0
  dsimp only [P] at hz
  rw [Polynomial.eval_sub, Polynomial.eval_zero, heval₁, heval₂, sub_eq_zero] at hz
  exact hz

end ThetaPairSum

/-! ### 3. Parameter extension and continuity for canonical Hirota functions -/

section Extension

private lemma kajiharaNoumi_extend_params {f : ℂ → ℂ} {m' n' r : ℕ}
    {x : Fin (m' + 1) → ℂ} {y : Fin (n' + 1) → ℂ} {δ : ℂ}
    (hnat : ∀ (M : Fin (m' + 1) → ℕ) (N : Fin (n' + 1) → ℕ),
      ∑ i, M i ≤ (m' + 1 + (n' + 1)) * (2 * r) →
      ∑ i, M i = ∑ k, N k →
      kajiharaNoumiSum f r x (fun i ↦ -(M i : ℂ) * δ) y (fun k ↦ -(N k : ℂ) * δ) δ =
        kajiharaNoumiSum f r y (fun k ↦ -(N k : ℂ) * δ) x (fun i ↦ -(M i : ℂ) * δ) δ)
    (hvan : ∀ {m₁ m₂ : ℕ} (C₁ : (Fin m₁ → ℕ) → ℂ) (C₂ : (Fin m₂ → ℕ) → ℂ)
      (p₁ q₁ : Fin m₁ → ℂ) (p₂ q₂ : Fin m₂ → ℂ) (D z₀ : ℂ),
      (∀ i, p₁ i - q₁ i = D) → (∀ k, p₂ k - q₂ k = D) →
      (∀ s : ℕ, s ≤ 2 * r →
        thetaPairSum f r δ C₁ p₁ q₁ (z₀ - (s : ℂ) * δ) =
          thetaPairSum f r δ C₂ p₂ q₂ (z₀ - (s : ℂ) * δ)) →
      ∀ z : ℂ, thetaPairSum f r δ C₁ p₁ q₁ z = thetaPairSum f r δ C₂ p₂ q₂ z) :
    ∀ (a : Fin (m' + 1) → ℂ) (b : Fin (n' + 1) → ℂ), ∑ i, a i = ∑ k, b k →
      kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
  have hstep1 : ∀ (a₀ : ℂ) (M : Fin (m' + 1) → ℕ) (N : Fin n' → ℕ),
      (∀ i, 0 < i.val → M i ≤ 2 * r) → (∀ k, N k ≤ 2 * r) →
      let a : Fin (m' + 1) → ℂ := Function.update (fun i ↦ -(M i : ℂ) * δ) 0 a₀
      let b : Fin (n' + 1) → ℂ := Fin.snoc (fun k ↦ -(N k : ℂ) * δ)
        (∑ i, a i - ∑ k : Fin n', -(N k : ℂ) * δ)
      kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
    intro a₀ M N hM hN a b
    let K : ℕ := ∑ k : Fin n', N k
    let D₀ : ℂ := (∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), -(M i : ℂ) * δ) -
      ∑ k : Fin n', -(N k : ℂ) * δ
    have hK_le : K ≤ n' * (2 * r) :=
      (Finset.sum_le_sum fun k _ ↦ hN k).trans (by simp [Finset.sum_const])
    have hM_sum_le : (∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), M i) ≤ m' * (2 * r) := by
      have hle := Finset.sum_le_sum (s := Finset.univ.erase (0 : Fin (m' + 1))) fun i hi ↦
        hM i (Fin.pos_of_ne_zero (Finset.ne_of_mem_erase hi))
      refine hle.trans ?_
      simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
    have ha_upd (z : ℂ) : Function.update a 0 (0 + z) =
        Function.update (fun i ↦ -(M i : ℂ) * δ) 0 z := by
      ext i
      by_cases hi : i = 0 <;> simp [a, hi]
    have hb_upd (z : ℂ) : Function.update b (Fin.last n') (D₀ + z) =
        Fin.snoc (fun k ↦ -(N k : ℂ) * δ) (D₀ + z) := by
      ext k
      induction k using Fin.lastCases with
      | last => simp [b]
      | cast j => simp [b, Fin.snoc_castSucc, Fin.castSucc_ne_last]
    obtain ⟨C₁, hC₁⟩ := kajiharaNoumiSum_split_one f r x a y b δ 0 (Fin.last n') 0 D₀
    obtain ⟨C₂, hC₂⟩ := kajiharaNoumiSum_split_one f r y b x a δ (Fin.last n') 0 D₀ 0
    simp only [add_zero, sub_zero] at hC₁ hC₂
    have hEq_z : ∀ z : ℂ,
        thetaPairSum f r δ C₁ (fun i ↦ x i - x 0) (fun i ↦ x i + y (Fin.last n') - D₀) z =
          thetaPairSum f r δ C₂ (fun k ↦ y k - y (Fin.last n') + D₀) (fun k ↦ y k + x 0) z := by
      refine hvan C₁ C₂ _ _ _ _ (-x 0 - y (Fin.last n') + D₀) (-(K : ℂ) * δ)
        (fun i ↦ by ring) (fun k ↦ by ring) fun s hs ↦ ?_
      let Ms : Fin (m' + 1) → ℕ := Function.update M 0 (K + s)
      let Ns : Fin (n' + 1) → ℕ := Fin.snoc N (s + ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), M i)
      have hsum_MN : ∑ i, Ms i = ∑ k, Ns k := by
        have h1 : ∑ i, Ms i = (K + s) + ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), M i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m' + 1)))]
          dsimp only [Ms]
          rw [Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have h2 : ∑ k, Ns k =
            (∑ k : Fin n', N k) + (s + ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), M i) := by
          rw [Fin.sum_univ_castSucc]
          simp [Ns, Fin.snoc_castSucc, Fin.snoc_last]
        rw [h1, h2]; dsimp only [K]; ring
      have hMs_sum : ∑ i, Ms i ≤ (m' + 1 + (n' + 1)) * (2 * r) := by
        have h1 : ∑ i, Ms i = (K + s) + ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), M i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m' + 1)))]
          dsimp only [Ms]
          rw [Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [h1]; nlinarith
      have ha_s : Function.update a 0 (0 + (-(K : ℂ) * δ - (s : ℂ) * δ)) =
          fun i ↦ -(Ms i : ℂ) * δ := by
        rw [ha_upd]; ext i
        by_cases hi : i = 0
        · subst hi; simp only [Ms, Function.update_self]; push_cast; ring
        · simp only [Ms, Function.update_of_ne hi]
      have hb_s : Function.update b (Fin.last n') (D₀ + (-(K : ℂ) * δ - (s : ℂ) * δ)) =
          fun k ↦ -(Ns k : ℂ) * δ := by
        rw [hb_upd]; ext k
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Ns]
          have hK_c : (K : ℂ) * δ = ∑ k : Fin n', (N k : ℂ) * δ := by
            simp only [K, Nat.cast_sum, Finset.sum_mul]
          have hD_eq : D₀ + (-(K : ℂ) * δ - (s : ℂ) * δ) =
              -(((s + ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), M i : ℕ) : ℂ) * δ) := by
            dsimp only [D₀]
            rw [show (-(K : ℂ) * δ) = -((K : ℂ) * δ) by ring, hK_c]
            simp only [neg_mul, Finset.sum_neg_distrib, Nat.cast_add, Nat.cast_sum]
            rw [add_mul, Finset.sum_mul]
            ring
          rw [hD_eq, neg_mul]
        | cast j => simp [Ns, Fin.snoc_castSucc]
      have hC₁s := hC₁ (-(K : ℂ) * δ - (s : ℂ) * δ)
      have hC₂s := hC₂ (-(K : ℂ) * δ - (s : ℂ) * δ)
      simp only [zero_add] at ha_s hC₁s hC₂s
      rw [show Function.update a 0 (-(K : ℂ) * δ - (s : ℂ) * δ) = fun i ↦ -(Ms i : ℂ) * δ from
          ha_s, hb_s] at hC₁s hC₂s
      rw [← hC₁s, ← hC₂s]
      exact hnat Ms Ns hMs_sum hsum_MN
    have hb_eq : Function.update b (Fin.last n') (D₀ + a₀) = b := by
      rw [hb_upd]; congr 1
      have ha_sum : ∑ i, a i = a₀ + ∑ i ∈ Finset.univ.erase 0, -(M i : ℂ) * δ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m' + 1)))]
        dsimp only [a]
        rw [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ by
          simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [ha_sum]; dsimp only [D₀]; ring
    have ha_eq : Function.update a 0 a₀ = a := by
      ext i; by_cases hi : i = 0 <;> simp [a, hi]
    have hfinal := hEq_z a₀
    have hC₁a := hC₁ a₀
    have hC₂a := hC₂ a₀
    simp only [zero_add] at hC₁a hC₂a
    rw [ha_eq, hb_eq] at hC₁a hC₂a
    rw [hC₁a, hC₂a]
    exact hfinal
  have hphase1 : ∀ (c : ℕ), 1 ≤ c → c ≤ m' + 1 →
      ∀ (a : Fin (m' + 1) → ℂ) (M : Fin (m' + 1) → ℕ) (N : Fin n' → ℕ),
        (∀ i : Fin (m' + 1), c ≤ i.val → a i = -(M i : ℂ) * δ) →
        (∀ i : Fin (m' + 1), c ≤ i.val → M i ≤ 2 * r) →
        (∀ k, N k ≤ 2 * r) →
        let b : Fin (n' + 1) → ℂ := Fin.snoc (fun k ↦ -(N k : ℂ) * δ)
          (∑ i, a i - ∑ k : Fin n', -(N k : ℂ) * δ)
        kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
    intro c hc1
    induction c with
    | zero => omega
    | succ c ih =>
      intro hc_le a M N ha_tail hM_tail hN b
      rcases eq_or_lt_of_le hc1 with hc_eq | hgt1
      · have hc0 : c = 0 := by omega
        subst hc0
        have h_eq_a : a = Function.update (fun i ↦ -(M i : ℂ) * δ) 0 (a 0) := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp
          · simp only [Function.update_of_ne hi]
            exact ha_tail i (Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h)))
        have hstep := hstep1 (a 0) M N (fun i hi ↦ hM_tail i hi) hN
        dsimp only at hstep
        rw [← h_eq_a] at hstep
        exact hstep
      · let i₀ : Fin (m' + 1) := ⟨c, by omega⟩
        let D₀ : ℂ := (∑ i ∈ Finset.univ.erase i₀, a i) - ∑ k : Fin n', -(N k : ℂ) * δ
        have hb_upd (z : ℂ) : Function.update b (Fin.last n') (D₀ + z) =
            Fin.snoc (fun k ↦ -(N k : ℂ) * δ)
              (∑ i, Function.update a i₀ z i - ∑ k : Fin n', -(N k : ℂ) * δ) := by
          ext k
          induction k using Fin.lastCases with
          | last =>
            simp only [Function.update_self, Fin.snoc_last]
            have hsum_a : ∑ i, Function.update a i₀ z i = z + ∑ i ∈ Finset.univ.erase i₀, a i := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
              congr 1
              exact Finset.sum_congr rfl fun i hi ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hi) z a
            rw [hsum_a]; dsimp only [D₀]; ring
          | cast j => simp [b, Fin.snoc_castSucc, Fin.castSucc_ne_last]
        obtain ⟨C₁, hC₁⟩ := kajiharaNoumiSum_split_one f r x a y b δ i₀ (Fin.last n') 0 D₀
        obtain ⟨C₂, hC₂⟩ := kajiharaNoumiSum_split_one f r y b x a δ (Fin.last n') i₀ D₀ 0
        simp only [add_zero, sub_zero] at hC₁ hC₂
        have hEq_z : ∀ z : ℂ,
            thetaPairSum f r δ C₁ (fun i ↦ x i - x i₀) (fun i ↦ x i + y (Fin.last n') - D₀) z =
              thetaPairSum f r δ C₂ (fun k ↦ y k - y (Fin.last n') + D₀)
                (fun k ↦ y k + x i₀) z := by
          refine hvan C₁ C₂ _ _ _ _ (-x i₀ - y (Fin.last n') + D₀) 0
            (fun i ↦ by ring) (fun k ↦ by ring) fun s hs ↦ ?_
          let M' := Function.update M i₀ s
          let a' := Function.update a i₀ (0 - (s : ℂ) * δ)
          have ha'_tail : ∀ i : Fin (m' + 1), c ≤ i.val → a' i = -(M' i : ℂ) * δ := fun i hi ↦ by
            by_cases hie : i = i₀
            · subst hie; simp [a', M']
            · have hi_ge : c + 1 ≤ i.val := by
                have hv : i.val ≠ c := fun h ↦ hie (Fin.ext h)
                omega
              simp only [a', M', Function.update_of_ne hie]
              exact ha_tail i hi_ge
          have hM'_tail : ∀ i : Fin (m' + 1), c ≤ i.val → M' i ≤ 2 * r := fun i hi ↦ by
            by_cases hie : i = i₀
            · subst hie; simpa [M'] using hs
            · have hi_ge : c + 1 ≤ i.val := by
                have hv : i.val ≠ c := fun h ↦ hie (Fin.ext h)
                omega
              simp only [M', Function.update_of_ne hie]
              exact hM_tail i hi_ge
          have hIH := ih (by omega) (by omega) a' M' N ha'_tail hM'_tail hN
          dsimp only at hIH
          have hC₁s := hC₁ (0 - (s : ℂ) * δ)
          have hC₂s := hC₂ (0 - (s : ℂ) * δ)
          simp only [zero_add] at hC₁s hC₂s
          rw [hb_upd (0 - (s : ℂ) * δ)] at hC₁s hC₂s
          rw [← hC₁s, ← hC₂s]
          exact hIH
        have hb_eq : Function.update b (Fin.last n') (D₀ + a i₀) = b := by
          rw [hb_upd]; ext k
          induction k using Fin.lastCases with
          | last => simp [b, Fin.snoc_last]
          | cast j => simp [b, Fin.snoc_castSucc]
        have ha_eq : Function.update a i₀ (a i₀) = a := by
          ext i; by_cases hi : i = i₀ <;> simp [hi]
        have hfinal := hEq_z (a i₀)
        have hC₁a := hC₁ (a i₀)
        have hC₂a := hC₂ (a i₀)
        simp only [zero_add] at hC₁a hC₂a
        rw [ha_eq, hb_eq] at hC₁a hC₂a
        rw [hC₁a, hC₂a]
        exact hfinal
  have hphase2 : ∀ (c : ℕ), c ≤ n' →
      ∀ (a : Fin (m' + 1) → ℂ) (b' : Fin n' → ℂ) (N : Fin n' → ℕ),
        (∀ k : Fin n', c ≤ k.val → b' k = -(N k : ℂ) * δ) →
        (∀ k : Fin n', c ≤ k.val → N k ≤ 2 * r) →
        let b : Fin (n' + 1) → ℂ := Fin.snoc b' (∑ i, a i - ∑ k : Fin n', b' k)
        kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
    intro c
    induction c with
    | zero =>
      intro _ a b' N hb_tail hN b
      have hb_eq : b' = fun k ↦ -(N k : ℂ) * δ := funext fun k ↦ hb_tail k (Nat.zero_le _)
      have h1 := hphase1 (m' + 1) (by omega) le_rfl a (fun _ ↦ 0) N
        (fun i hi ↦ absurd i.isLt (by omega)) (fun i hi ↦ absurd i.isLt (by omega))
        (fun k ↦ hN k (Nat.zero_le _))
      dsimp only at h1
      rwa [show b = Fin.snoc (fun k ↦ -(N k : ℂ) * δ)
        (∑ i, a i - ∑ k : Fin n', -(N k : ℂ) * δ) by simp [b, hb_eq]]
    | succ c ih =>
      intro hc_le a b' N hb_tail hN b
      let k₀ : Fin n' := ⟨c, by omega⟩
      let D₁ : ℂ := ∑ i, a i - ∑ k ∈ Finset.univ.erase k₀, b' k
      have hne : k₀.castSucc ≠ Fin.last n' := Fin.castSucc_ne_last k₀
      have hb_upd (z : ℂ) :
          Function.update (Function.update b k₀.castSucc z) (Fin.last n') (D₁ - z) =
            Fin.snoc (Function.update b' k₀ z)
              (∑ i, a i - ∑ k : Fin n', Function.update b' k₀ z k) := by
        ext k
        induction k using Fin.lastCases with
        | last =>
          simp only [Function.update_self, Fin.snoc_last]
          have hsum_b : ∑ k : Fin n', Function.update b' k₀ z k =
              z + ∑ k ∈ Finset.univ.erase k₀, b' k := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun k hk ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hk) z b'
          rw [hsum_b]; dsimp only [D₁]; ring
        | cast j =>
          rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j)]
          by_cases hj : j = k₀
          · subst hj; simp
          · rw [Function.update_of_ne (fun h ↦ hj (Fin.castSucc_injective _ h)),
              Function.update_of_ne hj]
            simp [b, Fin.snoc_castSucc]
      obtain ⟨C₁, hC₁⟩ := kajiharaNoumiSum_split_two_b f r x a y b δ hne D₁
      obtain ⟨C₂, hC₂⟩ := kajiharaNoumiSum_split_two_a f r y b x a δ hne D₁
      have hEq_z : ∀ z : ℂ,
          thetaPairSum f r δ C₁ (fun i ↦ x i + y (Fin.last n') - D₁)
              (fun i ↦ x i + y k₀.castSucc) z =
            thetaPairSum f r δ C₂ (fun k ↦ y k - y k₀.castSucc)
              (fun k ↦ y k - y (Fin.last n') + D₁) z := by
        refine hvan C₁ C₂ _ _ _ _ (y (Fin.last n') - y k₀.castSucc - D₁) 0
          (fun i ↦ by ring) (fun k ↦ by ring) fun s hs ↦ ?_
        let N' := Function.update N k₀ s
        let b'' := Function.update b' k₀ (0 - (s : ℂ) * δ)
        have hb''_tail : ∀ k : Fin n', c ≤ k.val → b'' k = -(N' k : ℂ) * δ := fun k hk ↦ by
          by_cases hke : k = k₀
          · subst hke; simp [b'', N']
          · have hk_ge : c + 1 ≤ k.val := by
              have hv : k.val ≠ c := fun h ↦ hke (Fin.ext h)
              omega
            simp only [b'', N', Function.update_of_ne hke]
            exact hb_tail k hk_ge
        have hN'_tail : ∀ k : Fin n', c ≤ k.val → N' k ≤ 2 * r := fun k hk ↦ by
          by_cases hke : k = k₀
          · subst hke; simpa [N'] using hs
          · have hk_ge : c + 1 ≤ k.val := by
              have hv : k.val ≠ c := fun h ↦ hke (Fin.ext h)
              omega
            simp only [N', Function.update_of_ne hke]
            exact hN k hk_ge
        have hIH := ih (by omega) a b'' N' hb''_tail hN'_tail
        dsimp only at hIH
        rw [← hC₁, ← hC₂, hb_upd (0 - (s : ℂ) * δ)]
        exact hIH
      have hb_eq : Function.update (Function.update b k₀.castSucc (b' k₀)) (Fin.last n')
          (D₁ - b' k₀) = b := by
        rw [hb_upd]; ext k
        induction k using Fin.lastCases with
        | last => simp [b, Fin.snoc_last]
        | cast j => simp [b, Fin.snoc_castSucc]
      have hfinal := hEq_z (b' k₀)
      rw [← hC₁, ← hC₂, hb_eq] at hfinal
      exact hfinal
  intro a b hbal
  have hb_snoc : b = Fin.snoc (fun k : Fin n' ↦ b k.castSucc)
      (∑ i, a i - ∑ k : Fin n', b k.castSucc) := by
    ext k
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      rw [hbal, Fin.sum_univ_castSucc]
      ring
    | cast j => simp [Fin.snoc_castSucc]
  have h2 := hphase2 n' le_rfl a (fun k ↦ b k.castSucc) (fun _ ↦ 0)
    (fun k hk ↦ absurd k.isLt (by omega)) (fun k hk ↦ absurd k.isLt (by omega))
  dsimp only at h2
  rwa [← hb_snoc] at h2

private lemma kajiharaNoumi_duality_of_dense {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    {m n : ℕ} (r : ℕ) {B : ℕ}
    (hGood : ∀ x : Fin m → ℂ, ∀ y : Fin n → ℂ, ∀ δ : ℂ, (x, y, δ) ∈ GoodParams f m n B →
      ∀ a : Fin m → ℂ, ∀ b : Fin n → ℂ, ∑ i, a i = ∑ k, b k →
        kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ)
    (hDense : Dense (GoodParams f m n B))
    {x a : Fin m → ℂ} {y b : Fin n → ℂ} {δ : ℂ} (hbal : ∑ i, a i = ∑ k, b k)
    (hx : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin m, ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin n, k ≠ l → f (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin n, ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy : ∀ i : Fin m, ∀ k : Fin n, ∀ s < r, f (x i + y k + (s : ℂ) * δ) ≠ 0) :
    kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
  let E := (Fin m → ℂ) × (Fin n → ℂ) × ℂ
  have hcont_sum : ∀ {p₁ p₂ : ℕ} (u₀ : Fin p₁ → ℂ) (α₀ : Fin p₁ → ℂ)
      (v₀ : Fin p₂ → ℂ) (β₀ : Fin p₂ → ℂ)
      (hu : ∀ i j : Fin p₁, i ≠ j → f (u₀ i - u₀ j) ≠ 0)
      (huδ : ∀ i j : Fin p₁, ∀ s < r, f (u₀ i - u₀ j + ((s : ℂ) + 1) * δ) ≠ 0)
      (huv : ∀ i : Fin p₁, ∀ k : Fin p₂, ∀ s < r, f (u₀ i + v₀ k + (s : ℂ) * δ) ≠ 0),
      ContinuousAt (fun p : (Fin p₁ → ℂ) × (Fin p₂ → ℂ) × ℂ ↦
        kajiharaNoumiSum f r p.1 α₀ p.2.1 β₀ p.2.2) (u₀, v₀, δ) := by
    intro p₁ p₂ u₀ α₀ v₀ β₀ hu huδ huv
    simp only [kajiharaNoumiSum_def]
    refine tendsto_finsetSum _ fun μ hμ ↦ ?_
    have hμ_le : ∀ i, μ i ≤ r := fun i ↦ by
      have hsum : ∑ j : Fin p₁, μ j = r := (Finset.mem_piAntidiag.mp hμ).1
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · refine ContinuousAt.div ?_ ?_ ?_
      · refine tendsto_finsetProd Finset.univ fun i _ ↦
          tendsto_finsetProd (Finset.Ioi i) fun j _ ↦ ?_
        exact (hf_diff.continuous.continuousAt.comp
          ((((continuous_apply i).comp continuous_fst).add
            (continuous_const.mul continuous_snd.snd)).sub
            (((continuous_apply j).comp continuous_fst).add
              (continuous_const.mul continuous_snd.snd))).continuousAt).tendsto
      · refine tendsto_finsetProd Finset.univ fun i _ ↦
          tendsto_finsetProd (Finset.Ioi i) fun j _ ↦ ?_
        exact (hf_diff.continuous.continuousAt.comp
          (((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply j).comp continuous_fst)).continuousAt).tendsto
      · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
          hu i j (ne_of_lt (Finset.mem_Ioi.mp hj))
    · refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦
        ContinuousAt.div ?_ ?_ ?_
      · simp only [thetaShiftFac_def]
        refine tendsto_finsetProd (Finset.range (μ i)) fun s _ ↦ ?_
        exact (hf_diff.continuous.continuousAt.comp
          (((((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply j).comp continuous_fst)).add continuous_const).add
            (continuous_const.mul continuous_snd.snd)).continuousAt).tendsto
      · simp only [thetaShiftFac_def]
        refine tendsto_finsetProd (Finset.range (μ i)) fun s _ ↦ ?_
        exact (hf_diff.continuous.continuousAt.comp
          (((((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply j).comp continuous_fst)).add continuous_snd.snd).add
            (continuous_const.mul continuous_snd.snd)).continuousAt).tendsto
      · refine thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ ?_
        rw [show u₀ i - u₀ j + δ + (s : ℂ) * δ = u₀ i - u₀ j + ((s : ℂ) + 1) * δ by ring]
        exact huδ i j s (lt_of_lt_of_le hs (hμ_le i))
    · refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun k _ ↦
        ContinuousAt.div ?_ ?_ ?_
      · simp only [thetaShiftFac_def]
        refine tendsto_finsetProd (Finset.range (μ i)) fun s _ ↦ ?_
        exact (hf_diff.continuous.continuousAt.comp
          (((((continuous_apply i).comp continuous_fst).add
            ((continuous_apply k).comp continuous_snd.fst)).sub continuous_const).add
            (continuous_const.mul continuous_snd.snd)).continuousAt).tendsto
      · simp only [thetaShiftFac_def]
        refine tendsto_finsetProd (Finset.range (μ i)) fun s _ ↦ ?_
        exact (hf_diff.continuous.continuousAt.comp
          ((((continuous_apply i).comp continuous_fst).add
            ((continuous_apply k).comp continuous_snd.fst)).add
            (continuous_const.mul continuous_snd.snd)).continuousAt).tendsto
      · exact thetaShiftFac_ne_zero_iff.mpr fun s hs ↦ huv i k s (lt_of_lt_of_le hs (hμ_le i))
  have hcontL : ContinuousAt (fun p : E ↦ kajiharaNoumiSum f r p.1 a p.2.1 b p.2.2) (x, y, δ) :=
    hcont_sum x a y b hx hxδ hxy
  have hcontR : ContinuousAt (fun p : E ↦ kajiharaNoumiSum f r p.2.1 b p.1 a p.2.2) (x, y, δ) := by
    have hcont' := hcont_sum y b x a hy hyδ fun k i s hs ↦ by
      rw [add_comm (y k) (x i)]; exact hxy i k s hs
    let swapE : E → (Fin n → ℂ) × (Fin m → ℂ) × ℂ := fun p ↦ (p.2.1, p.1, p.2.2)
    have hswap_cont : Continuous swapE :=
      continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
    change ContinuousAt ((fun q : (Fin n → ℂ) × (Fin m → ℂ) × ℂ ↦
        kajiharaNoumiSum f r q.1 b q.2.1 a q.2.2) ∘ swapE) (x, y, δ)
    exact hcont'.comp_of_eq hswap_cont.continuousAt rfl
  have hnebot : (𝓝[(GoodParams f m n B)] (x, y, δ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hDense (x, y, δ))
  exact tendsto_nhds_unique (hcontL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (eventually_nhdsWithin_of_forall fun p hp ↦
        hGood p.1 p.2.1 p.2.2 hp a b hbal) fun _ h ↦ h.symm))

private lemma kajiharaNoumi_duality_goodParams_base {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m' n' : ℕ} (r : ℕ)
    (hvan : ∀ {m₁ m₂ : ℕ} (δ : ℂ) (C₁ : (Fin m₁ → ℕ) → ℂ) (C₂ : (Fin m₂ → ℕ) → ℂ)
      (p₁ q₁ : Fin m₁ → ℂ) (p₂ q₂ : Fin m₂ → ℂ) (D z₀ : ℂ),
      (∀ s : ℕ, 1 ≤ s → s ≤ 2 * r → f ((s : ℂ) * δ) ≠ 0) →
      (∀ i, p₁ i - q₁ i = D) → (∀ k, p₂ k - q₂ k = D) →
      (∀ s : ℕ, s ≤ 2 * r →
        thetaPairSum f r δ C₁ p₁ q₁ (z₀ - (s : ℂ) * δ) =
          thetaPairSum f r δ C₂ p₂ q₂ (z₀ - (s : ℂ) * δ)) →
      ∀ z : ℂ, thetaPairSum f r δ C₁ p₁ q₁ z = thetaPairSum f r δ C₂ p₂ q₂ z) :
    ∀ {x a : Fin (m' + 1) → ℂ} {y b : Fin (n' + 1) → ℂ} {δ : ℂ},
      ∑ i, a i = ∑ k, b k →
      (∀ i j : Fin (m' + 1), i ≠ j → f (x i - x j) ≠ 0) →
      (∀ i j : Fin (m' + 1), ∀ s < r, f (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0) →
      (∀ k l : Fin (n' + 1), k ≠ l → f (y k - y l) ≠ 0) →
      (∀ k l : Fin (n' + 1), ∀ s < r, f (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0) →
      (∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r, f (x i + y k + (s : ℂ) * δ) ≠ 0) →
      kajiharaNoumiSum f r x a y b δ = kajiharaNoumiSum f r y b x a δ := by
  let B := 2 * (m' + 1 + (n' + 1)) * (2 * r + 1) + 1
  have hDense := (isOpen_dense_goodParams hf.differentiable hf.exists_ne_zero
    (m' + 1) (n' + 1) B).2
  refine fun {x a y b δ} hbal hx hxδ hy hyδ hxy ↦
    kajiharaNoumi_duality_of_dense hf.differentiable r
      (fun x' y' δ' hp' ↦ kajiharaNoumi_extend_params (f := f) (m' := m') (n' := n') (r := r)
        (fun M N hM_sum hMN ↦ ?_)
        (fun C₁ C₂ p₁ q₁ p₂ q₂ D z₀ ↦ hvan δ' C₁ C₂ p₁ q₁ p₂ q₂ D z₀
          (fun s hs1 hs2 ↦ hp'.1 (s : ℤ) (by omega) (by
            rw [Int.natAbs_natCast]; dsimp only [B]; nlinarith))))
      hDense hbal hx hxδ hy hyδ hxy
  have hS_le : ∑ i, M i ≤ B := by
    have h1 : (m' + 1 + (n' + 1)) * (2 * r) ≤ B := by dsimp only [B]; nlinarith
    exact hM_sum.trans h1
  refine kajiharaNoumi_duality_neg_nat hf r M N hMN x' y' δ'
    (fun s hs0 hs ↦ hp'.1 s hs0 (hs.trans hS_le))
    (fun i j hij s hs ↦ hp'.2.1 i j hij s (hs.trans hS_le))
    (fun k l hkl s hs ↦ hp'.2.2.1 k l hkl s (hs.trans hS_le))
    (fun i k s hs ↦ hp'.2.2.2 i k s ?_)
  have hMi : M i ≤ ∑ i', M i' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hNk : N k ≤ ∑ k', N k' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have h2S : M i + N k ≤ B := by
    have : 2 * ((m' + 1 + (n' + 1)) * (2 * r)) ≤ B := by dsimp only [B]; nlinarith
    omega
  exact hs.trans h2S

/-- Kajihara--Noumi duality for `UpperHalfPlane.jacobiOddTheta` with `1 ≤ m` and `1 ≤ n`. -/
theorem kajiharaNoumi_duality_jacobiOddTheta (τ : ℍ) {m' n' : ℕ} (r : ℕ)
    {x a : Fin (m' + 1) → ℂ} {y b : Fin (n' + 1) → ℂ} {δ : ℂ}
    (hbal : ∑ i, a i = ∑ k, b k)
    (hx : ∀ i j : Fin (m' + 1), i ≠ j → τ.jacobiOddTheta (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin (m' + 1), ∀ s < r,
      τ.jacobiOddTheta (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin (n' + 1), k ≠ l → τ.jacobiOddTheta (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin (n' + 1), ∀ s < r,
      τ.jacobiOddTheta (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy : ∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r,
      τ.jacobiOddTheta (x i + y k + (s : ℂ) * δ) ≠ 0) :
    kajiharaNoumiSum τ.jacobiOddTheta r x a y b δ =
      kajiharaNoumiSum τ.jacobiOddTheta r y b x a δ :=
  kajiharaNoumi_duality_goodParams_base (Complex.isHirotaEntire_jacobiOddTheta τ) r
    (fun δ' C₁ C₂ p₁ q₁ p₂ q₂ D z₀ hδ hpq₁ hpq₂ hvan ↦
      thetaPairSum_sub_eq_zero_of_jacobiOddTheta τ r δ' D z₀ C₁ C₂ p₁ q₁ p₂ q₂ hpq₁ hpq₂
        (fun s hs1 hs2 hmem ↦
          hδ s hs1 hs2 ((UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ _).mpr hmem))
        hvan)
    hbal hx hxδ hy hyδ hxy

/-- Kajihara--Noumi duality for `Complex.sin` with `1 ≤ m` and `1 ≤ n`. -/
theorem kajiharaNoumi_duality_sin {m' n' : ℕ} (r : ℕ)
    {x a : Fin (m' + 1) → ℂ} {y b : Fin (n' + 1) → ℂ} {δ : ℂ}
    (hbal : ∑ i, a i = ∑ k, b k)
    (hx : ∀ i j : Fin (m' + 1), i ≠ j → Complex.sin (x i - x j) ≠ 0)
    (hxδ : ∀ i j : Fin (m' + 1), ∀ s < r, Complex.sin (x i - x j + ((s : ℂ) + 1) * δ) ≠ 0)
    (hy : ∀ k l : Fin (n' + 1), k ≠ l → Complex.sin (y k - y l) ≠ 0)
    (hyδ : ∀ k l : Fin (n' + 1), ∀ s < r, Complex.sin (y k - y l + ((s : ℂ) + 1) * δ) ≠ 0)
    (hxy : ∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r,
      Complex.sin (x i + y k + (s : ℂ) * δ) ≠ 0) :
    kajiharaNoumiSum Complex.sin r x a y b δ = kajiharaNoumiSum Complex.sin r y b x a δ :=
  kajiharaNoumi_duality_goodParams_base Complex.isHirotaEntire_sin r
    (fun δ' C₁ C₂ p₁ q₁ p₂ q₂ _ z₀ hδ _ _ hvan ↦
      thetaPairSum_sub_eq_zero_of_sin r δ' z₀ C₁ C₂ p₁ q₁ p₂ q₂ hδ hvan)
    hbal hx hxδ hy hyδ hxy

/-- Kajihara--Noumi duality for `id` with `1 ≤ m` and `1 ≤ n`. -/
theorem kajiharaNoumi_duality_id {m' n' : ℕ} (r : ℕ)
    {x a : Fin (m' + 1) → ℂ} {y b : Fin (n' + 1) → ℂ} {δ : ℂ}
    (hbal : ∑ i, a i = ∑ k, b k)
    (hx : ∀ i j : Fin (m' + 1), i ≠ j → x i - x j ≠ 0)
    (hxδ : ∀ i j : Fin (m' + 1), ∀ s < r, x i - x j + ((s : ℂ) + 1) * δ ≠ 0)
    (hy : ∀ k l : Fin (n' + 1), k ≠ l → y k - y l ≠ 0)
    (hyδ : ∀ k l : Fin (n' + 1), ∀ s < r, y k - y l + ((s : ℂ) + 1) * δ ≠ 0)
    (hxy : ∀ i : Fin (m' + 1), ∀ k : Fin (n' + 1), ∀ s < r, x i + y k + (s : ℂ) * δ ≠ 0) :
    kajiharaNoumiSum id r x a y b δ = kajiharaNoumiSum id r y b x a δ :=
  kajiharaNoumi_duality_goodParams_base Complex.isHirotaEntire_id r
    (fun δ' C₁ C₂ p₁ q₁ p₂ q₂ _ z₀ hδ _ _ hvan ↦
      thetaPairSum_sub_eq_zero_of_id r δ' z₀ C₁ C₂ p₁ q₁ p₂ q₂ hδ hvan)
    hbal hx hxδ hy hyδ hxy

end Extension

end RuijsenaarsMacdonald
