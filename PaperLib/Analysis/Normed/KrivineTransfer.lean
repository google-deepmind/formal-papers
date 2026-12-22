module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import PaperLib.Analysis.Normed.KrivineSpreadingUncond

/-!
# Brunel–Sucheston Spreading Model Transfer and Finite-Dimensional Krivine Block Theorem

This module completes the spreading-model and finite-dimensional compactness transfer for Krivine's
`ℓ_p` (`1 < p < ∞`) block theorem:

1. Given any `C`-equivalent norm `ν₀` on `ℕ →₀ ℝ`, we extract a spreading model `μ₀` via an
   iterated ultrafilter limit (`iterLim`), apply
   `PaperLib.exists_lp_orderedBlock_of_spreading_raw` to obtain `(1 + ε / 2)`-equivalent ordered
   blocks in `μ₀`, and transfer them back to `ν₀` along a strictly increasing index map
   `g : Fin M → ℕ` using `PaperLib.exists_lp_net_transfer` and
   `PaperLib.equiv_normalize_of_approx`.
2. By a finite-dimensional ultrafilter compactness argument, we deduce the coordinate-space finite
   Krivine block theorem `PaperLib.exists_lp_finite_block_equiv` on `Fin n → ℝ`.

## Main declarations

- `PaperLib.exists_lp_orderedBlock_of_equiv`: ordered `(1 + ε)`-equivalent `ℓ_p^m` block extraction
  from any `ℓ_p`-equivalent norm on `ℕ →₀ ℝ`.
- `PaperLib.exists_lp_finite_block_equiv`: finite-dimensional coordinate-space Krivine `ℓ_p`
  (`1 < p < ∞`) block theorem on `Fin n → ℝ`.

*:
  - `thm:blt-ordered-block-equiv`: `exists_lp_orderedBlock_of_equiv`.
  - `thm:blt-finite-block-equiv`: `exists_lp_finite_block_equiv`.
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib

private def lpNormSeq (p : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)

private def lpNormFin (p : ℝ) {m : ℕ} (b : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, |b j| ^ p) ^ (1 / p)

private lemma lpNormFin_nonneg {p : ℝ} {m : ℕ} (b : Fin m → ℝ) : 0 ≤ lpNormFin p b :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

private lemma lpNormSeq_nonneg {p : ℝ} (a : ℕ →₀ ℝ) : 0 ≤ lpNormSeq p a :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

private lemma lpNormSeq_zero {p : ℝ} (hp : 0 < p) : lpNormSeq p 0 = 0 := by
  simp only [lpNormSeq, Finsupp.support_zero, Finset.sum_empty]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

private lemma lpNormSeq_single {p : ℝ} (hp : 0 < p) (k : ℕ) (c : ℝ) :
    lpNormSeq p (Finsupp.single k c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [lpNormSeq_zero hp]
  · simp only [lpNormSeq, Finsupp.support_single k hc, Finset.sum_singleton,
      Finsupp.single_eq_same]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma mapDomain_apply_inj {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply' Set.univ x (Set.subset_univ _) hf.injOn (Set.mem_univ a)

private lemma lpNormSeq_eq_sum_of_sub {p : ℝ} (hp : 0 < p) (a : ℕ →₀ ℝ)
    {s : Finset ℕ} (hs : a.support ⊆ s) :
    lpNormSeq p a = (∑ k ∈ s, |a k| ^ p) ^ (1 / p) := by
  dsimp [lpNormSeq]
  congr 1
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  rw [Finsupp.notMem_support_iff.1 hk, abs_zero, Real.zero_rpow hp.ne']

private lemma finsupp_finset_sum_apply {ι : Type*}
    (s : Finset ι) (f : ι → ℕ →₀ ℝ) (k : ℕ) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private lemma lpNormSeq_sum_single_inj {p : ℝ} (hp : 0 < p) {M : ℕ}
    {g : Fin M → ℕ} (hg : Function.Injective g) (c : Fin M → ℝ) :
    lpNormSeq p (∑ i : Fin M, c i • Finsupp.single (g i) 1) = lpNormFin p c := by
  let v : ℕ →₀ ℝ := ∑ i : Fin M, c i • Finsupp.single (g i) 1
  have hsupp : v.support ⊆ Finset.univ.image g := by
    intro k hk
    rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hk
    by_contra hnot
    refine hk (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hne : g i ≠ k := fun h ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
    simp [Finsupp.single_eq_of_ne' hne]
  rw [lpNormSeq_eq_sum_of_sub hp v hsupp,
    Finset.sum_image (fun _ _ _ _ h ↦ hg h)]
  dsimp [lpNormFin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : v (g i) = c i := by
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Finsupp.single_eq_of_ne' (fun h ↦ hj (hg h))]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hv]

private lemma tendsto_limUnder_of_Icc {𝒰 : Ultrafilter ℕ} {f : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ n in (𝒰 : Filter ℕ), f n ∈ Set.Icc a b) :
    Tendsto f (𝒰 : Filter ℕ) (𝓝 (limUnder (𝒰 : Filter ℕ) f)) ∧
      limUnder (𝒰 : Filter ℕ) f ∈ Set.Icc a b := by
  have hle : (𝒰.map f : Filter ℝ) ≤ 𝓟 (Set.Icc a b) := by
    rw [le_principal_iff]
    exact hf
  obtain ⟨y, _, hy_le⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) hle
  have htf : Tendsto f (𝒰 : Filter ℕ) (𝓝 y) := hy_le
  have hlim : Tendsto f (𝒰 : Filter ℕ) (𝓝 (limUnder (𝒰 : Filter ℕ) f)) :=
    tendsto_nhds_limUnder ⟨y, htf⟩
  exact ⟨hlim, isClosed_Icc.mem_of_tendsto hlim hf⟩

/-- Iterated ultrafilter limit over `Fin M → ℕ`. -/
private def iterLim (𝒰 : Ultrafilter ℕ) :
    ∀ M : ℕ, ((Fin M → ℕ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | M + 1, f => limUnder (𝒰 : Filter ℕ) fun k ↦ iterLim 𝒰 M fun g ↦ f (Fin.cons k g)

private lemma iterLim_mem_Icc (𝒰 : Ultrafilter ℕ) {a b : ℝ} :
    ∀ (M : ℕ) (f : (Fin M → ℕ) → ℝ),
      (∀ g, f g ∈ Set.Icc a b) → iterLim 𝒰 M f ∈ Set.Icc a b
  | 0, _, hf => hf Fin.elim0
  | M + 1, f, hf =>
    (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f (Fin.cons k g)) (fun g ↦ hf (Fin.cons k g)))).2

private lemma iterLim_le_of_strictMono (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {a b : ℝ} :
    ∀ (M : ℕ) (f₁ f₂ : (Fin M → ℕ) → ℝ) (N₀ : ℕ),
      (∀ g, f₁ g ∈ Set.Icc a b) → (∀ g, f₂ g ∈ Set.Icc a b) →
      (∀ g, (∀ i, N₀ < g i) → StrictMono g → f₁ g ≤ f₂ g) →
      iterLim 𝒰 M f₁ ≤ iterLim 𝒰 M f₂
  | 0, _, _, _, _, _, hle =>
    hle Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  | M + 1, f₁, f₂, N₀, h1, h2, hle => by
    dsimp only [iterLim]
    have ht1 := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f₁ (Fin.cons k g)) (fun g ↦ h1 _))).1
    have ht2 := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f₂ (Fin.cons k g)) (fun g ↦ h2 _))).1
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    have hev : ∀ᶠ k in (𝒰 : Filter ℕ), N₀ < k := h𝒰 (Filter.eventually_gt_atTop N₀)
    refine hev.mono fun k hk ↦ iterLim_le_of_strictMono 𝒰 h𝒰 M _ _ k
      (fun g ↦ h1 _) (fun g ↦ h2 _) fun g hg_gt hg_sm ↦ hle (Fin.cons k g) ?_ ?_
    · intro i
      refine Fin.cases hk (fun j ↦ hk.trans (hg_gt j)) i
    · intro i₁
      refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁
      · intro i₂
        refine Fin.cases (fun hi ↦ (lt_irrefl _ hi).elim) (fun j₂ _ ↦ hg_gt j₂) i₂
      · intro i₂
        refine Fin.cases (fun hi ↦ (Nat.not_lt_zero _ hi).elim)
          (fun j₂ hi ↦ hg_sm (Fin.succ_lt_succ_iff.1 hi)) i₂

private lemma iterLim_add_le (𝒰 : Ultrafilter ℕ) {a b : ℝ} :
    ∀ (M : ℕ) (f f₁ f₂ : (Fin M → ℕ) → ℝ),
      (∀ g, f g ∈ Set.Icc a b) → (∀ g, f₁ g ∈ Set.Icc a b) → (∀ g, f₂ g ∈ Set.Icc a b) →
      (∀ g, f g ≤ f₁ g + f₂ g) → iterLim 𝒰 M f ≤ iterLim 𝒰 M f₁ + iterLim 𝒰 M f₂
  | 0, _, _, _, _, _, _, h => h Fin.elim0
  | M + 1, f, f₁, f₂, hf, h1, h2, h => by
    dsimp only [iterLim]
    have htf := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f (Fin.cons k g)) (fun g ↦ hf _))).1
    have ht1 := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f₁ (Fin.cons k g)) (fun g ↦ h1 _))).1
    have ht2 := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f₂ (Fin.cons k g)) (fun g ↦ h2 _))).1
    exact le_of_tendsto_of_tendsto' htf (ht1.add ht2) fun k ↦
      iterLim_add_le 𝒰 M _ _ _ (fun g ↦ hf _) (fun g ↦ h1 _) (fun g ↦ h2 _) (fun g ↦ h _)

private lemma iterLim_const_mul (𝒰 : Ultrafilter ℕ) {a b : ℝ} (c : ℝ) :
    ∀ (M : ℕ) (f : (Fin M → ℕ) → ℝ), (∀ g, f g ∈ Set.Icc a b) →
      iterLim 𝒰 M (fun g ↦ c * f g) = c * iterLim 𝒰 M f
  | 0, _, _ => rfl
  | M + 1, f, hf => by
    dsimp only [iterLim]
    have heq : (fun k ↦ iterLim 𝒰 M fun g ↦ c * f (Fin.cons k g)) =
        (fun k ↦ c * iterLim 𝒰 M fun g ↦ f (Fin.cons k g)) :=
      funext fun k ↦ iterLim_const_mul 𝒰 c M (fun g ↦ f (Fin.cons k g)) (fun g ↦ hf _)
    rw [heq]
    have ht := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
      iterLim_mem_Icc 𝒰 M (fun g ↦ f (Fin.cons k g)) (fun g ↦ hf _))).1
    exact (ht.const_mul c).limUnder_eq

private lemma iterLim_const (𝒰 : Ultrafilter ℕ) (c : ℝ) :
    ∀ M : ℕ, iterLim 𝒰 M (fun _ ↦ c) = c
  | 0 => rfl
  | M + 1 => by
    dsimp only [iterLim]
    simp_rw [iterLim_const 𝒰 c M]
    exact (tendsto_const_nhds (f := (𝒰 : Filter ℕ)) (x := c)).limUnder_eq

private lemma iterLim_comp_strictMono (𝒰 : Ultrafilter ℕ) {a b : ℝ} :
    ∀ (M K : ℕ) (ψ : Fin K → Fin M) (_ : StrictMono ψ)
      (f : (Fin M → ℕ) → ℝ) (h : (Fin K → ℕ) → ℝ),
      (∀ g, h g ∈ Set.Icc a b) → (∀ g, f g = h (g ∘ ψ)) →
      iterLim 𝒰 M f = iterLim 𝒰 K h
  | 0, K, ψ, _, f, h, _, hfh => by
    cases K with
    | zero =>
      have : f Fin.elim0 = h Fin.elim0 := by
        simpa [Subsingleton.elim (Fin.elim0 ∘ ψ) Fin.elim0] using hfh Fin.elim0
      exact this
    | succ K' => exact (ψ 0).elim0
  | M + 1, K, ψ, hψ, f, h, hh, hfh => by
    dsimp only [iterLim]
    by_cases h0 : ∃ i : Fin K, ψ i = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      cases K with
      | zero => exact i₀.elim0
      | succ K' =>
        dsimp only [iterLim]
        have hψ0 : ψ 0 = 0 := by
          by_contra hne
          have hlt : (0 : Fin (K' + 1)) < i₀ :=
            Fin.pos_of_ne_zero fun h ↦ hne (h ▸ hi₀)
          have := hψ hlt
          rw [hi₀] at this
          exact Fin.not_lt_zero _ this
        have hψ_pos : ∀ j : Fin K', ψ j.succ ≠ 0 := fun j h ↦ by
          have := hψ (Fin.succ_pos j)
          rw [hψ0, h] at this
          exact lt_irrefl _ this
        let ψ' : Fin K' → Fin M := fun j ↦ (ψ j.succ).pred (hψ_pos j)
        have hψ'_sm : StrictMono ψ' := fun j₁ j₂ hj ↦ by
          have := hψ (Fin.succ_lt_succ_iff.2 hj)
          have h1 : (ψ' j₁).succ = ψ j₁.succ := Fin.succ_pred _ _
          have h2 : (ψ' j₂).succ = ψ j₂.succ := Fin.succ_pred _ _
          exact Fin.succ_lt_succ_iff.1 (by rwa [h1, h2])
        have hstep : ∀ k : ℕ,
            iterLim 𝒰 M (fun g ↦ f (Fin.cons k g)) =
              iterLim 𝒰 K' (fun g' ↦ h (Fin.cons k g')) := fun k ↦
          iterLim_comp_strictMono 𝒰 M K' ψ' hψ'_sm _ _ (fun g' ↦ hh _) fun g ↦ by
            rw [hfh (Fin.cons k g)]
            congr 1
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [Function.comp, hψ0]
            · simp only [Function.comp, Fin.cons_succ]
              rw [← Fin.succ_pred (ψ j.succ) (hψ_pos j), Fin.cons_succ]
        simp_rw [hstep]
    · push Not at h0
      let ψ' : Fin K → Fin M := fun j ↦ (ψ j).pred (h0 j)
      have hψ'_sm : StrictMono ψ' := fun j₁ j₂ hj ↦ by
        have := hψ hj
        have h1 : (ψ' j₁).succ = ψ j₁ := Fin.succ_pred _ _
        have h2 : (ψ' j₂).succ = ψ j₂ := Fin.succ_pred _ _
        exact Fin.succ_lt_succ_iff.1 (by rwa [h1, h2])
      have hstep : ∀ k : ℕ, iterLim 𝒰 M (fun g ↦ f (Fin.cons k g)) = iterLim 𝒰 K h := fun k ↦
        iterLim_comp_strictMono 𝒰 M K ψ' hψ'_sm _ h hh fun g ↦ by
          rw [hfh (Fin.cons k g)]
          congr 1
          ext i
          simp only [Function.comp]
          rw [← Fin.succ_pred (ψ i) (h0 i), Fin.cons_succ]
      simp_rw [hstep]
      exact (tendsto_const_nhds (f := (𝒰 : Filter ℕ)) (x := iterLim 𝒰 K h)).limUnder_eq

private lemma exists_strictMono_iterLim_approx (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {a b : ℝ} :
    ∀ (M : ℕ) (ι : Type*) (s : Finset ι) (F : ι → (Fin M → ℕ) → ℝ) (N₀ : ℕ) {δ : ℝ},
      0 < δ → (∀ i ∈ s, ∀ g, F i g ∈ Set.Icc a b) →
      ∃ g : Fin M → ℕ, (∀ r, N₀ < g r) ∧ StrictMono g ∧
        ∀ i ∈ s, |F i g - iterLim 𝒰 M (F i)| < δ
  | 0, _, _, _, _, _, hδ, _ =>
    ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun _ _ ↦ by simpa [iterLim] using hδ⟩
  | M + 1, ι, s, F, N₀, δ, hδ, hbdd => by
    have hev_all : ∀ᶠ k in (𝒰 : Filter ℕ),
        N₀ < k ∧ ∀ i ∈ s,
          |iterLim 𝒰 M (fun g' ↦ F i (Fin.cons k g')) - iterLim 𝒰 (M + 1) (F i)| < δ / 2 := by
      have hgt : ∀ᶠ k in (𝒰 : Filter ℕ), N₀ < k := h𝒰 (Filter.eventually_gt_atTop N₀)
      refine hgt.and ?_
      rw [Filter.eventually_all_finset]
      intro i hi
      have ht := (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := a) (b := b) (Eventually.of_forall fun k ↦
        iterLim_mem_Icc 𝒰 M (fun g' ↦ F i (Fin.cons k g')) (fun g' ↦ hbdd i hi _))).1
      exact (Metric.tendsto_nhds.1 ht (δ / 2) (half_pos hδ)).mono fun k hk ↦ by
        simpa [Real.dist_eq, iterLim] using hk
    obtain ⟨k, hk_gt, hk_approx⟩ := 𝒰.nonempty_of_mem hev_all
    obtain ⟨g', hg'_gt, hg'_sm, hg'_approx⟩ :=
      exists_strictMono_iterLim_approx 𝒰 h𝒰 M ι s (fun i g' ↦ F i (Fin.cons k g')) k
        (half_pos hδ) (fun i hi g' ↦ hbdd i hi _)
    refine ⟨Fin.cons k g', ?_, ?_, fun i hi ↦ ?_⟩
    · intro r; exact Fin.cases hk_gt (fun j ↦ hk_gt.trans (hg'_gt j)) r
    · intro r₁
      refine Fin.cases ?_ (fun j₁ ↦ ?_) r₁
      · intro r₂
        refine Fin.cases (fun hr ↦ (lt_irrefl _ hr).elim) (fun j₂ _ ↦ hg'_gt j₂) r₂
      · intro r₂
        refine Fin.cases (fun hr ↦ (Nat.not_lt_zero _ hr).elim)
          (fun j₂ hr ↦ hg'_sm (Fin.succ_lt_succ_iff.1 hr)) r₂
    · have h1 := hg'_approx i hi
      have h2 := hk_approx i hi
      have heq : F i (Fin.cons k g') - iterLim 𝒰 (M + 1) (F i) =
          (F i (Fin.cons k g') - iterLim 𝒰 M (fun g' ↦ F i (Fin.cons k g'))) +
            (iterLim 𝒰 M (fun g' ↦ F i (Fin.cons k g')) - iterLim 𝒰 (M + 1) (F i)) := by ring
      rw [heq]
      linarith [abs_add_le (F i (Fin.cons k g') - iterLim 𝒰 M (fun g' ↦ F i (Fin.cons k g')))
        (iterLim 𝒰 M (fun g' ↦ F i (Fin.cons k g')) - iterLim 𝒰 (M + 1) (F i))]

private def suppBound (a : ℕ →₀ ℝ) : ℕ := a.support.sup (· + 1)

private lemma lt_suppBound_of_mem {a : ℕ →₀ ℝ} {k : ℕ} (hk : k ∈ a.support) :
    k < suppBound a :=
  Nat.lt_of_succ_le (Finset.le_sup (f := fun n : ℕ ↦ n + 1) hk)

private lemma suppBound_le_iff {a : ℕ →₀ ℝ} {M : ℕ} :
    suppBound a ≤ M ↔ ∀ k ∈ a.support, k < M := by
  simp only [suppBound, Finset.sup_le_iff]
  exact ⟨fun h k hk ↦ Nat.lt_of_succ_le (h k hk), fun h k hk ↦ h k hk⟩

private def spreadVal (𝒰 : Ultrafilter ℕ) (ν₀ : (ℕ →₀ ℝ) → ℝ)
    (a : ℕ →₀ ℝ) : ℝ :=
  iterLim 𝒰 (suppBound a) fun g ↦ ν₀ (∑ i : Fin (suppBound a), a i.val • Finsupp.single (g i) 1)

private lemma spreadVal_eq_iterLim {𝒰 : Ultrafilter ℕ} {p C : ℝ} (hp : 1 < p) (hC : 1 ≤ C)
    {ν₀ : (ℕ →₀ ℝ) → ℝ}
    (hlow : ∀ a, C⁻¹ * lpNormSeq p a ≤ ν₀ a) (hup : ∀ a, ν₀ a ≤ lpNormSeq p a)
    (a : ℕ →₀ ℝ) {M : ℕ} (hM : ∀ k ∈ a.support, k < M) :
    spreadVal 𝒰 ν₀ a = iterLim 𝒰 M fun g ↦ ν₀ (∑ i : Fin M, a i.val • Finsupp.single (g i) 1) := by
  have hle : suppBound a ≤ M := suppBound_le_iff.2 hM
  let ψ : Fin (suppBound a) → Fin M := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have hψ : StrictMono ψ := fun _ _ h ↦ h
  have hR : ∀ (N : ℕ) (g : Fin N → ℕ),
      ν₀ (∑ i : Fin N, a i.val • Finsupp.single (g i) 1) ∈
        Set.Icc (0 : ℝ) (∑ k ∈ a.support, |a k|) := fun N g ↦ by
    have hnn : 0 ≤ ν₀ (∑ i : Fin N, a i.val • Finsupp.single (g i) 1) :=
      le_trans (mul_nonneg (inv_nonneg.2 (by linarith)) (lpNormSeq_nonneg _)) (hlow _)
    refine ⟨hnn, (hup _).trans ?_⟩
    have hp_pos : 0 < p := by linarith
    have hpt : ∀ k : ℕ, |(∑ i : Fin N, a i.val • Finsupp.single (g i) 1) k| ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ g i = k), |a i.val| := fun k ↦ by
      rw [finsupp_finset_sum_apply]
      calc |∑ i : Fin N, (a i.val • Finsupp.single (g i) (1 : ℝ)) k|
          ≤ ∑ i : Fin N, |(a i.val • Finsupp.single (g i) (1 : ℝ)) k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ g i = k), |a i.val| := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : g i = k
            · simp [hi]
            · simp [hi, Finsupp.single_eq_of_ne' hi]
    let v : ℕ →₀ ℝ := ∑ i : Fin N, a i.val • Finsupp.single (g i) 1
    have hv_sum : ∑ k ∈ v.support, |v k| ≤ ∑ k ∈ a.support, |a k| := by
      have hsub : v.support ⊆ Finset.univ.image g := by
        intro k hk
        rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hk
        by_contra hnot
        refine hk (Finset.sum_eq_zero fun i _ ↦ ?_)
        have hne : g i ≠ k := fun h ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
        simp [Finsupp.single_eq_of_ne' hne]
      calc ∑ k ∈ v.support, |v k|
          ≤ ∑ k ∈ v.support, ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ g i = k), |a i.val| :=
            Finset.sum_le_sum fun k _ ↦ hpt k
        _ ≤ ∑ k ∈ Finset.univ.image g,
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ g i = k), |a i.val| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        _ = ∑ i : Fin N, |a i.val| := Finset.sum_fiberwise_of_maps_to
              (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i)) _
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val ∈ a.support), |a i.val| := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.val ∈ a.support
            · simp [hi]
            · simp [hi, Finsupp.notMem_support_iff.1 hi]
        _ ≤ ∑ k ∈ a.support, |a k| := by
            rw [← Finset.sum_image (f := fun k ↦ |a k|)
              (g := fun i : Fin N ↦ i.val) (fun _ _ _ _ h ↦ Fin.ext h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
                exact (Finset.mem_filter.1 hi).2)
              (fun _ _ _ ↦ abs_nonneg _)
    have hlp_le_l1 : lpNormSeq p v ≤ ∑ k ∈ v.support, |v k| := by
      let S1 : ℝ := ∑ k ∈ v.support, |v k|
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hterm : ∀ k ∈ v.support, |v k| ^ p ≤ |v k| * S1 ^ (p - 1) := fun k hk ↦ by
        have hleS : |v k| ≤ S1 :=
          Finset.single_le_sum (f := fun j ↦ |v j|) (fun _ _ ↦ abs_nonneg _) hk
        have hpow : |v k| ^ (p - 1) ≤ S1 ^ (p - 1) :=
          Real.rpow_le_rpow (abs_nonneg _) hleS (by linarith)
        have h1 : |v k| ^ p = |v k| * |v k| ^ (p - 1) := by
          have : |v k| ^ (1 + (p - 1)) = |v k| ^ (1 : ℝ) * |v k| ^ (p - 1) := by
            by_cases h0 : |v k| = 0
            · simp [h0, Real.zero_rpow hp_pos.ne']
            · exact Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) 1 (p - 1)
          simpa [Real.rpow_one] using this
        rw [h1]
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      have hsum_p : ∑ k ∈ v.support, |v k| ^ p ≤ S1 ^ p := by
        calc ∑ k ∈ v.support, |v k| ^ p
            ≤ ∑ k ∈ v.support, |v k| * S1 ^ (p - 1) := Finset.sum_le_sum hterm
          _ = S1 * S1 ^ (p - 1) := by rw [← Finset.sum_mul]
          _ = S1 ^ p := by
              by_cases h0 : S1 = 0
              · simp [h0, Real.zero_rpow hp_pos.ne']
              · have := Real.rpow_add (lt_of_le_of_ne hS1_nn (Ne.symm h0)) 1 (p - 1)
                simpa [Real.rpow_one] using this.symm
      calc lpNormSeq p v ≤ (S1 ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
              hsum_p (by positivity)
        _ = S1 := by rw [← Real.rpow_mul hS1_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    exact hlp_le_l1.trans hv_sum
  symm
  refine iterLim_comp_strictMono 𝒰 M (suppBound a) ψ hψ _ _ (hR (suppBound a)) fun g ↦ ?_
  congr 1
  have hzero_out : ∀ i : Fin M, i ∉ Finset.univ.image ψ →
      a i.val • Finsupp.single (g i) (1 : ℝ) = 0 := fun i hi ↦ by
    have ha0 : a i.val = 0 := by
      by_contra hne
      have hlt : i.val < suppBound a := lt_suppBound_of_mem (Finsupp.mem_support_iff.2 hne)
      exact hi (Finset.mem_image.2 ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [ha0, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ψ))
      (fun i _ hi ↦ hzero_out i hi),
    Finset.sum_image (fun _ _ _ _ h ↦ hψ.injective h)]
  rfl

/-- Ordered `(1 + ε)`-equivalent `ℓ_p^m` block extraction from any `ℓ_p`-equivalent norm `ν₀` on
`ℕ →₀ ℝ` (`1 < p < ∞`) via Brunel–Sucheston spreading-model extraction. -/
theorem exists_lp_orderedBlock_of_equiv
    {p C ε : ℝ} {m : ℕ} (hp : 1 < p) (hC : 1 ≤ C) (hm : 1 ≤ m) (hε : 0 < ε)
    (ν₀ : (ℕ →₀ ℝ) → ℝ)
    (hzero : ν₀ 0 = 0)
    (hsmul : ∀ (c : ℝ) (a : ℕ →₀ ℝ), ν₀ (c • a) = |c| * ν₀ a)
    (htri : ∀ (a b : ℕ →₀ ℝ), ν₀ (a + b) ≤ ν₀ a + ν₀ b)
    (hlow : ∀ (a : ℕ →₀ ℝ), C⁻¹ * (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p) ≤ ν₀ a)
    (hup : ∀ (a : ℕ →₀ ℝ), ν₀ a ≤ (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)) :
    ∃ w : Fin m → ℕ →₀ ℝ,
      (∀ j, (w j).support.Nonempty) ∧
      (∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ (w j₁).support, ∀ v ∈ (w j₂).support, u < v) ∧
      (∀ j, ν₀ (w j) = 1) ∧
      ∀ b : Fin m → ℝ,
        (1 + ε)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤ ν₀ (∑ j : Fin m, b j • w j) ∧
          ν₀ (∑ j : Fin m, b j • w j) ≤ (1 + ε) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := by linarith
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let μ₀ : (ℕ →₀ ℝ) → ℝ := spreadVal 𝒰 ν₀
  have hbdd_M : ∀ (a : ℕ →₀ ℝ) (M : ℕ) (g : Fin M → ℕ),
      ν₀ (∑ i : Fin M, a i.val • Finsupp.single (g i) 1) ∈
        Set.Icc (0 : ℝ) (∑ i : Fin M, |a i.val|) := fun a M g ↦ by
    refine ⟨le_trans (mul_nonneg (inv_nonneg.2 hC_pos.le) (lpNormSeq_nonneg _)) (hlow _), ?_⟩
    have hts : ∀ s : Finset (Fin M),
        ν₀ (∑ i ∈ s, a i.val • Finsupp.single (g i) 1) ≤
          ∑ i ∈ s, ν₀ (a i.val • Finsupp.single (g i) 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hzero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (htri _ _).trans (add_le_add le_rfl ih)
    refine (hts Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hsmul]
    have hs1 : ν₀ (Finsupp.single (g i) 1) ≤ 1 := by
      have h1 := hup (Finsupp.single (g i) 1)
      have h2 := lpNormSeq_single hp_pos (g i) 1
      dsimp [lpNormSeq] at h2
      rw [h2, abs_one] at h1
      exact h1
    nlinarith [abs_nonneg (a i.val)]
  have hμ0_zero : μ₀ 0 = 0 := by
    have h0 : suppBound (0 : ℕ →₀ ℝ) = 0 := by simp [suppBound]
    dsimp [μ₀, spreadVal]; rw [h0]; simp [iterLim, hzero]
  have hμ0_smul : ∀ c a, μ₀ (c • a) = |c| * μ₀ a := fun c a ↦ by
    let M : ℕ := suppBound a
    have hMa : ∀ k ∈ a.support, k < M := fun k hk ↦ lt_suppBound_of_mem hk
    have hMca : ∀ k ∈ (c • a).support, k < M := fun k hk ↦
      hMa k (Finsupp.support_smul hk)
    dsimp only [μ₀]
    rw [spreadVal_eq_iterLim hp hC hlow hup (c • a) hMca,
      spreadVal_eq_iterLim hp hC hlow hup a hMa]
    have heq : (fun g : Fin M → ℕ ↦ ν₀ (∑ i : Fin M, (c • a) i.val • Finsupp.single (g i) 1)) =
        fun g ↦ |c| * ν₀ (∑ i : Fin M, a i.val • Finsupp.single (g i) 1) := funext fun g ↦ by
      simp only [smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hsmul]
    rw [heq]
    exact iterLim_const_mul 𝒰 |c| M _ (hbdd_M a M)
  have hμ0_tri : ∀ a b, μ₀ (a + b) ≤ μ₀ a + μ₀ b := fun a b ↦ by
    let M : ℕ := max (suppBound a) (suppBound b)
    have hMa : ∀ k ∈ a.support, k < M := fun k hk ↦
      lt_of_lt_of_le (lt_suppBound_of_mem hk) (le_max_left _ _)
    have hMb : ∀ k ∈ b.support, k < M := fun k hk ↦
      lt_of_lt_of_le (lt_suppBound_of_mem hk) (le_max_right _ _)
    have hMab : ∀ k ∈ (a + b).support, k < M := fun k hk ↦ by
      rcases Finset.mem_union.1 (Finsupp.support_add hk) with ha | hb
      · exact hMa k ha
      · exact hMb k hb
    dsimp only [μ₀]
    rw [spreadVal_eq_iterLim hp hC hlow hup (a + b) hMab,
      spreadVal_eq_iterLim hp hC hlow hup a hMa,
      spreadVal_eq_iterLim hp hC hlow hup b hMb]
    let R : ℝ := ∑ i : Fin M, (|a i.val| + |b i.val|)
    have hba : ∀ g : Fin M → ℕ, ν₀ (∑ i : Fin M, a i.val • Finsupp.single (g i) 1) ∈
        Set.Icc (0 : ℝ) R := fun g ↦
      ⟨(hbdd_M a M g).1, (hbdd_M a M g).2.trans
        (Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (abs_nonneg _))⟩
    have hbb : ∀ g : Fin M → ℕ, ν₀ (∑ i : Fin M, b i.val • Finsupp.single (g i) 1) ∈
        Set.Icc (0 : ℝ) R := fun g ↦
      ⟨(hbdd_M b M g).1, (hbdd_M b M g).2.trans
        (Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_left (abs_nonneg _))⟩
    have hbab : ∀ g : Fin M → ℕ, ν₀ (∑ i : Fin M, (a + b) i.val • Finsupp.single (g i) 1) ∈
        Set.Icc (0 : ℝ) R := fun g ↦
      ⟨(hbdd_M (a + b) M g).1, (hbdd_M (a + b) M g).2.trans
        (Finset.sum_le_sum fun i _ ↦ abs_add_le (a i.val) (b i.val))⟩
    exact iterLim_add_le 𝒰 M _ _ _ hbab hba hbb fun g ↦ by
      simp only [add_apply, add_smul, Finset.sum_add_distrib]
      exact htri _ _
  have hμ0_spread : ∀ a φ, StrictMono φ → μ₀ (Finsupp.mapDomain φ a) = μ₀ a := fun a φ hφ ↦ by
    let M : ℕ := φ (suppBound a) + 1
    have hMφ : ∀ k ∈ (Finsupp.mapDomain φ a).support, k < M := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hk)
      exact lt_trans (hφ (lt_suppBound_of_mem hj)) (Nat.lt_succ_self _)
    dsimp only [μ₀]
    rw [spreadVal_eq_iterLim hp hC hlow hup (Finsupp.mapDomain φ a) hMφ]
    let ψ : Fin (suppBound a) → Fin M := fun j ↦
      ⟨φ j.val, lt_trans (hφ j.isLt) (Nat.lt_succ_self _)⟩
    have hψ : StrictMono ψ := fun _ _ h ↦ hφ h
    refine iterLim_comp_strictMono 𝒰 M (suppBound a) ψ hψ _ _ (hbdd_M a (suppBound a)) fun g ↦ ?_
    congr 1
    have hzero_out : ∀ i : Fin M, i ∉ Finset.univ.image ψ →
        (Finsupp.mapDomain φ a) i.val • Finsupp.single (g i) (1 : ℝ) = 0 := fun i hi ↦ by
      have ha0 : (Finsupp.mapDomain φ a) i.val = 0 := by
        by_contra hne
        obtain ⟨j, hj, hji⟩ :=
          Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne))
        exact hi (Finset.mem_image.2 ⟨⟨j, lt_suppBound_of_mem hj⟩, Finset.mem_univ _, Fin.ext hji⟩)
      rw [ha0, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ψ))
        (fun i _ hi ↦ hzero_out i hi),
      Finset.sum_image (fun _ _ _ _ h ↦ hψ.injective h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ψ]
    rw [mapDomain_apply_inj hφ.injective]
    rfl
  have hμ0_lo_up : ∀ a, C⁻¹ * lpNormSeq p a ≤ μ₀ a ∧ μ₀ a ≤ lpNormSeq p a := fun a ↦ by
    let M : ℕ := suppBound a
    let hR : ℝ := max (lpNormSeq p a) (∑ i : Fin M, |a i.val|)
    have hfa : ∀ g : Fin M → ℕ, ν₀ (∑ i : Fin M, a i.val • Finsupp.single (g i) 1) ∈
        Set.Icc (0 : ℝ) hR := fun g ↦
      ⟨(hbdd_M a M g).1, (hbdd_M a M g).2.trans (le_max_right _ _)⟩
    have hlp_eq : ∀ g : Fin M → ℕ, StrictMono g →
        lpNormSeq p (∑ i : Fin M, a i.val • Finsupp.single (g i) 1) = lpNormSeq p a := fun g hg ↦ by
      rw [lpNormSeq_sum_single_inj hp_pos hg.injective (fun i : Fin M ↦ a i.val)]
      have hsub : a.support ⊆ Finset.range M := fun k hk ↦
        Finset.mem_range.2 (lt_suppBound_of_mem hk)
      rw [lpNormSeq_eq_sum_of_sub hp_pos a hsub]
      dsimp [lpNormFin]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun k ↦ |a k| ^ p) M
    constructor
    · rw [← iterLim_const 𝒰 (C⁻¹ * lpNormSeq p a) M]
      refine iterLim_le_of_strictMono 𝒰 h𝒰 M _ _ 0
        (fun _ ↦ ⟨mul_nonneg (inv_nonneg.2 hC_pos.le) (lpNormSeq_nonneg a),
          (mul_le_of_le_one_left (lpNormSeq_nonneg a) ((inv_le_one₀ hC_pos).2 hC)).trans
            (le_max_left _ _)⟩)
        hfa fun g _ hg ↦ by
          rw [← hlp_eq g hg]; exact hlow _
    · rw [← iterLim_const 𝒰 (lpNormSeq p a) M]
      refine iterLim_le_of_strictMono 𝒰 h𝒰 M _ _ 0 hfa
        (fun _ ↦ ⟨lpNormSeq_nonneg a, le_max_left _ _⟩) fun g _ hg ↦ by
          rw [← hlp_eq g hg]; exact hup _
  -- Apply alternating-block spreading extraction to `μ₀` with `ε₀ := ε / 2`.
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  obtain ⟨w, _, hw_ord, hw_norm, hw_eq⟩ :=
    exists_lp_orderedBlock_of_spreading_raw hp hC hm hε₀ μ₀
      hμ0_zero hμ0_smul hμ0_tri hμ0_spread (fun a ↦ (hμ0_lo_up a).1) (fun a ↦ (hμ0_lo_up a).2)
  -- Transfer from `μ₀` to `ν₀` along a strictly increasing `g : Fin M → ℕ`.
  let M : ℕ := Finset.univ.sup fun j : Fin m ↦ suppBound (w j)
  have hM_lt : ∀ (j : Fin m), ∀ k ∈ (w j).support, k < M := fun j k hk ↦
    lt_of_lt_of_le (lt_suppBound_of_mem hk)
      (Finset.le_sup (f := fun j : Fin m ↦ suppBound (w j)) (Finset.mem_univ j))
  let δ : ℝ := min (1 / 2) (min ((ε - ε₀) / (2 + ε)) (((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < (ε - ε₀) / (2 + ε) := div_pos (by dsimp [ε₀]; linarith) (by linarith)
    have h2 : 0 < ((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2 := by
      have : (1 + ε)⁻¹ < (1 + ε₀)⁻¹ :=
        (inv_lt_inv₀ (by linarith) (by linarith)).2 (by dsimp [ε₀]; linarith)
      linarith
    positivity
  let Sw : ℝ := ∑ j : Fin m, (lpNormSeq p (w j) + 1)
  let Bw : ℝ := Sw * (m : ℝ)
  have hBw_pos : 0 < Bw := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have j0 : Fin m := ⟨0, hm⟩
    have hSw : 0 < Sw := lt_of_lt_of_le (by linarith [lpNormSeq_nonneg (p := p) (w j0)])
      (Finset.single_le_sum (f := fun j : Fin m ↦ lpNormSeq p (w j) + 1)
        (fun i _ ↦ by linarith [lpNormSeq_nonneg (p := p) (w i)]) (Finset.mem_univ j0))
    positivity
  obtain ⟨F, hF⟩ := exists_lp_net_transfer hp.le hm hBw_pos hδ_pos
  let vecOf : (Fin m → ℝ) → ℕ →₀ ℝ := fun x ↦ ∑ j : Fin m, x j • w j
  have hvec_lt : ∀ x : Fin m → ℝ, ∀ k ∈ (vecOf x).support, k < M := by
    intro x k hk
    rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hk
    by_contra hge
    refine hk (Finset.sum_eq_zero fun j _ ↦ ?_)
    have hnot : k ∉ (w j).support := fun hm' ↦ hge (hM_lt j k hm')
    simp [Finsupp.notMem_support_iff.1 hnot]
  let Rnet : ℝ := ∑ x ∈ F, ∑ i : Fin M, |(vecOf x) i.val|
  have hnet_bdd : ∀ x ∈ F, ∀ g : Fin M → ℕ,
      ν₀ (∑ i : Fin M, (vecOf x) i.val • Finsupp.single (g i) 1) ∈ Set.Icc (0 : ℝ) Rnet :=
    fun x hx g ↦
      ⟨(hbdd_M (vecOf x) M g).1, (hbdd_M (vecOf x) M g).2.trans
        (Finset.single_le_sum (f := fun y ↦ ∑ i : Fin M, |(vecOf y) i.val|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hx)⟩
  obtain ⟨g, _, hg_sm, hg_approx⟩ :=
    exists_strictMono_iterLim_approx 𝒰 h𝒰 M (Fin m → ℝ) F
      (fun x g ↦ ν₀ (∑ i : Fin M, (vecOf x) i.val • Finsupp.single (g i) 1))
      0 (half_pos hδ_pos) hnet_bdd
  let wg : Fin m → ℕ →₀ ℝ := fun j ↦ ∑ i : Fin M, (w j) i.val • Finsupp.single (g i) 1
  have hwg_comb : ∀ b : Fin m → ℝ,
      ∑ j : Fin m, b j • wg j = ∑ i : Fin M, (vecOf b) i.val • Finsupp.single (g i) 1 := fun b ↦ by
    dsimp [wg, vecOf]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finsupp_finset_sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hwg_lp : ∀ j : Fin m, lpNormSeq p (wg j) = lpNormSeq p (w j) := fun j ↦ by
    rw [lpNormSeq_sum_single_inj hp_pos hg_sm.injective (fun i : Fin M ↦ (w j) i.val)]
    have hsub : (w j).support ⊆ Finset.range M := fun k hk ↦ Finset.mem_range.2 (hM_lt j k hk)
    rw [lpNormSeq_eq_sum_of_sub hp_pos (w j) hsub]
    dsimp [lpNormFin]; congr 1
    exact Fin.sum_univ_eq_sum_range (fun k ↦ |(w j) k| ^ p) M
  have hcomb_up : ∀ (ν : (ℕ →₀ ℝ) → ℝ) (v : Fin m → ℕ →₀ ℝ),
      (∀ c a, ν (c • a) = |c| * ν a) → (∀ a b, ν (a + b) ≤ ν a + ν b) →
      (∀ a, ν a ≤ lpNormSeq p a) → (∀ j, lpNormSeq p (v j) = lpNormSeq p (w j)) →
      ∀ b : Fin m → ℝ, ν (∑ j : Fin m, b j • v j) ≤ Bw * lpNormFin p b := by
    intro ν v hvh hvt hvu hvlp b
    have htri_sum : ∀ (s : Finset (Fin m)),
        ν (∑ j ∈ s, b j • v j) ≤ ∑ j ∈ s, ν (b j • v j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ν 0 = 0 := by simpa using hvh 0 0
        simp [h0]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        exact (hvt _ _).trans (add_le_add le_rfl ih)
    refine (htri_sum Finset.univ).trans ?_
    have hterm : ∀ j : Fin m, ν (b j • v j) ≤ Sw * lpNormFin p b := fun j ↦ by
      rw [hvh]
      have hbj : |b j| ≤ lpNormFin p b := by
        have h1 : |b j| ^ p ≤ ∑ i : Fin m, |b i| ^ p :=
          Finset.single_le_sum (f := fun i ↦ |b i| ^ p)
            (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
        calc |b j| = (|b j| ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ lpNormFin p b := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h1
              (by positivity)
      have hvj : ν (v j) ≤ Sw :=
        (hvu (v j)).trans ((hvlp j).le.trans ((le_add_of_nonneg_right zero_le_one).trans
          (Finset.single_le_sum (f := fun i : Fin m ↦ lpNormSeq p (w i) + 1)
            (fun i _ ↦ by linarith [lpNormSeq_nonneg (p := p) (w i)]) (Finset.mem_univ j))))
      have hv_nn : 0 ≤ ν (v j) := by
        have h0 : ν 0 = 0 := by simpa using hvh 0 0
        have := hvt (v j) (-(v j))
        have hneg : ν (-(v j)) = ν (v j) := by simpa using hvh (-1) (v j)
        rw [add_neg_cancel, h0, hneg] at this; linarith
      calc |b j| * ν (v j)
          ≤ lpNormFin p b * Sw := mul_le_mul hbj hvj hv_nn (lpNormFin_nonneg b)
        _ = Sw * lpNormFin p b := mul_comm _ _
    calc ∑ j : Fin m, ν (b j • v j)
        ≤ ∑ _j : Fin m, Sw * lpNormFin p b := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = Bw * lpNormFin p b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [Bw]; ring
  have happrox_g : ∀ b : Fin m → ℝ,
      |μ₀ (∑ j : Fin m, b j • w j) - ν₀ (∑ j : Fin m, b j • wg j)| ≤
        δ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) :=
    hF (fun b ↦ μ₀ (∑ j, b j • w j)) (fun b ↦ ν₀ (∑ j, b j • wg j))
      (fun c b ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hμ0_smul])
      (fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact hμ0_tri _ _)
      (hcomb_up μ₀ w hμ0_smul hμ0_tri (fun a ↦ (hμ0_lo_up a).2) (fun _ ↦ rfl))
      (fun c b ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hsmul])
      (fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact htri _ _)
      (hcomb_up ν₀ wg hsmul htri hup hwg_lp)
      (fun x hx ↦ by
        rw [hwg_comb x, abs_sub_comm]
        have heq := spreadVal_eq_iterLim (𝒰 := 𝒰) hp hC hlow hup (vecOf x) (hvec_lt x)
        have hμ_eq : μ₀ (∑ j : Fin m, x j • w j) = spreadVal 𝒰 ν₀ (vecOf x) := rfl
        rw [hμ_eq, heq]
        exact (hg_approx x hx).le)
  have hsingle_w : ∀ j : Fin m,
      ∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i = w j := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsingle_wg : ∀ j : Fin m,
      ∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • wg i = wg j := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1_unit : ∀ j : Fin m,
      μ₀ (∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i) = 1 := fun j ↦ by
    rw [hsingle_w j, hw_norm j]
  obtain ⟨hs_pos, hnorm_eq⟩ := equiv_normalize_of_approx hp_pos hε₀ (by dsimp [ε₀]; linarith)
    hδ_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) h1_unit hw_eq happrox_g
  let u : Fin m → ℕ →₀ ℝ := fun j ↦ (ν₀ (wg j))⁻¹ • wg j
  have hwg_pos : ∀ j : Fin m, 0 < ν₀ (wg j) := fun j ↦ by
    have h := hs_pos j; rwa [hsingle_wg j] at h
  have hu_norm : ∀ j : Fin m, ν₀ (u j) = 1 := fun j ↦ by
    dsimp [u]; rw [hsmul, abs_of_pos (inv_pos.2 (hwg_pos j)), inv_mul_cancel₀ (hwg_pos j).ne']
  have hu_ne : ∀ j : Fin m, (u j).support.Nonempty := fun j ↦ by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    have h1 := hu_norm j; rw [hempty, hzero] at h1; norm_num at h1
  have hu_supp_img : ∀ (j : Fin m) (k : ℕ), k ∈ (u j).support →
      ∃ i : Fin M, g i = k ∧ i.val ∈ (w j).support := by
    intro j k hk
    rw [Finsupp.mem_support_iff] at hk
    dsimp [u, wg] at hk
    rw [smul_apply, smul_eq_mul, finsupp_finset_sum_apply] at hk
    by_contra hno
    push Not at hno
    refine hk (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_))
    by_cases hgi : g i = k
    · have hw0 : (w j) i.val = 0 := Finsupp.notMem_support_iff.1 (hno i hgi)
      simp [hw0]
    · simp [Finsupp.single_eq_of_ne' hgi]
  have hu_ord : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ →
      ∀ a ∈ (u j₁).support, ∀ b ∈ (u j₂).support, a < b := by
    intro j₁ j₂ hj a ha b hb
    obtain ⟨i₁, rfl, hi₁⟩ := hu_supp_img j₁ a ha
    obtain ⟨i₂, rfl, hi₂⟩ := hu_supp_img j₂ b hb
    exact hg_sm (hw_ord hj _ hi₁ _ hi₂)
  refine ⟨u, hu_ne, hu_ord, hu_norm, fun b ↦ ?_⟩
  have hsum_eq : ∑ j : Fin m, b j • u j =
      ∑ j : Fin m,
        (b j / ν₀ (∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • wg i)) •
          wg j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsingle_wg j]; dsimp [u]; rw [smul_smul, div_eq_mul_inv]
  rw [hsum_eq]
  exact hnorm_eq b

/-- Finite-dimensional coordinate-space Krivine `ℓ_p` (`1 < p < ∞`) block theorem:
for all `p > 1`, `m ≥ 1`, `C ≥ 1`, and `ε > 0`, there exists `n ≥ 1` such that every norm
`ν : (Fin n → ℝ) → ℝ` satisfying `C⁻¹ * ‖a‖_p ≤ ν a ≤ ‖a‖_p` admits ordered nonempty block supports
`S : Fin m → Finset (Fin n)` and coefficients `c : Fin n → ℝ` whose block vectors are normalized
and `(1 + ε)`-equivalent to the `ℓ_p^m` basis. -/
theorem exists_lp_finite_block_equiv {p : ℝ} (hp : 1 < p)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ (ν : (Fin n → ℝ) → ℝ),
        ν 0 = 0 →
        (∀ (c : ℝ) (a : Fin n → ℝ), ν (c • a) = |c| * ν a) →
        (∀ (a b : Fin n → ℝ), ν (a + b) ≤ ν a + ν b) →
        (∀ a : Fin n → ℝ,
          C⁻¹ * (∑ i : Fin n, |a i| ^ p) ^ (1 / p) ≤ ν a ∧
            ν a ≤ (∑ i : Fin n, |a i| ^ p) ^ (1 / p)) →
        ∃ (S : Fin m → Finset (Fin n)) (c : Fin n → ℝ),
          (∀ j, (S j).Nonempty) ∧
          (∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ S j₁, ∀ v ∈ S j₂, u < v) ∧
          (∀ j : Fin m, ν (fun i ↦ if i ∈ S j then c i else 0) = 1) ∧
          ∀ b : Fin m → ℝ,
            (1 + ε)⁻¹ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) ≤
                ν (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0) ∧
              ν (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0) ≤
                (1 + ε) * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := by linarith
  by_contra hno
  push Not at hno
  have hbad : ∀ n : ℕ, ∃ ν : (Fin (n + 1) → ℝ) → ℝ,
      ν 0 = 0 ∧
      (∀ (c : ℝ) (a : Fin (n + 1) → ℝ), ν (c • a) = |c| * ν a) ∧
      (∀ (a b : Fin (n + 1) → ℝ), ν (a + b) ≤ ν a + ν b) ∧
      (∀ a : Fin (n + 1) → ℝ,
        C⁻¹ * lpNormFin p a ≤ ν a ∧ ν a ≤ lpNormFin p a) ∧
      ∀ (S : Fin m → Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ),
        (∀ j, (S j).Nonempty) →
        (∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ S j₁, ∀ v ∈ S j₂, u < v) →
        (∀ j : Fin m, ν (fun i ↦ if i ∈ S j then c i else 0) = 1) →
        ∃ b : Fin m → ℝ,
          ν (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0) <
              (1 + ε)⁻¹ * lpNormFin p b ∨
            (1 + ε) * lpNormFin p b <
              ν (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0) := fun n ↦ by
    obtain ⟨ν, h0, hsm, htr, heq, hfail⟩ := hno (n + 1) (Nat.succ_pos n)
    refine ⟨ν, h0, hsm, htr, heq, fun S c hne hord hnorm ↦ ?_⟩
    obtain ⟨b, hb⟩ := hfail S c hne hord hnorm
    refine ⟨b, ?_⟩
    by_cases h1 : (1 + ε)⁻¹ * lpNormFin p b ≤
        ν (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0)
    · exact Or.inr (hb h1)
    · exact Or.inl (lt_of_not_ge h1)
  choose ν hν0 hνsmul hνtri hνeq hfail using hbad
  let normN : ℕ → (ℕ →₀ ℝ) → ℝ := fun n a ↦ ν n (fun i : Fin (n + 1) ↦ a i.val)
  have hnormN_nn : ∀ n a, 0 ≤ normN n a := fun n a ↦
    le_trans (mul_nonneg (inv_nonneg.2 hC_pos.le) (lpNormFin_nonneg _)) (hνeq n _).1
  have hnormN_up : ∀ n a, normN n a ≤ lpNormSeq p a := fun n a ↦ by
    refine (hνeq n _).2.trans ?_
    dsimp [lpNormFin, lpNormSeq]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_ (by positivity)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ |a k| ^ p) (n + 1)]
    have hsub : (Finset.range (n + 1)).filter (fun k ↦ k ∈ a.support) ⊆ a.support :=
      fun _ hk ↦ (Finset.mem_filter.1 hk).2
    calc ∑ k ∈ Finset.range (n + 1), |a k| ^ p
        = ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k ∈ a.support), |a k| ^ p := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k ∈ a.support
          · simp [hk]
          · simp [hk, Finsupp.notMem_support_iff.1 hk, Real.zero_rpow hp_pos.ne']
      _ ≤ ∑ k ∈ a.support, |a k| ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) p
  have hnormN_lo : ∀ n a, (∀ k ∈ a.support, k < n + 1) → C⁻¹ * lpNormSeq p a ≤ normN n a := by
    intro n a hsupp
    have hsub : a.support ⊆ Finset.range (n + 1) := fun k hk ↦ Finset.mem_range.2 (hsupp k hk)
    have hlp : lpNormSeq p a = lpNormFin p (fun i : Fin (n + 1) ↦ a i.val) := by
      rw [lpNormSeq_eq_sum_of_sub hp_pos a hsub]
      dsimp [lpNormFin]; congr 1
      exact (Fin.sum_univ_eq_sum_range (fun k ↦ |a k| ^ p) (n + 1)).symm
    rw [hlp]
    exact (hνeq n _).1
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let ν₀ : (ℕ →₀ ℝ) → ℝ := fun a ↦ limUnder (𝒰 : Filter ℕ) (fun n ↦ normN n a)
  have hν₀_tendsto : ∀ a, Tendsto (fun n ↦ normN n a) (𝒰 : Filter ℕ) (𝓝 (ν₀ a)) := fun a ↦
    (tendsto_limUnder_of_Icc (𝒰 := 𝒰) (a := 0) (b := lpNormSeq p a)
      (Eventually.of_forall fun n ↦ ⟨hnormN_nn n a, hnormN_up n a⟩)).1
  have hν₀_zero : ν₀ 0 = 0 := by
    have h0 : (fun n ↦ normN n 0) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      change ν n 0 = 0; exact hν0 n
    dsimp [ν₀]; rw [h0]
    exact (tendsto_const_nhds (f := (𝒰 : Filter ℕ)) (x := (0 : ℝ))).limUnder_eq
  have hν₀_smul : ∀ c a, ν₀ (c • a) = |c| * ν₀ a := fun c a ↦ by
    have hsc : (fun n ↦ normN n (c • a)) = fun n ↦ |c| * normN n a := funext fun n ↦ by
      change ν n (c • fun i : Fin (n + 1) ↦ a i.val) = |c| * ν n (fun i : Fin (n + 1) ↦ a i.val)
      exact hνsmul n c _
    dsimp [ν₀]; rw [hsc]
    exact ((hν₀_tendsto a).const_mul |c|).limUnder_eq
  have hν₀_tri : ∀ a b, ν₀ (a + b) ≤ ν₀ a + ν₀ b := fun a b ↦
    le_of_tendsto_of_tendsto' (hν₀_tendsto (a + b)) ((hν₀_tendsto a).add (hν₀_tendsto b)) fun n ↦ by
      change ν n ((fun i : Fin (n + 1) ↦ a i.val) + (fun i : Fin (n + 1) ↦ b i.val)) ≤ _
      exact hνtri n _ _
  have hν₀_lo : ∀ a, C⁻¹ * lpNormSeq p a ≤ ν₀ a := fun a ↦ by
    have hge : ∀ᶠ n in (𝒰 : Filter ℕ), suppBound a ≤ n :=
      h𝒰 (Filter.eventually_ge_atTop (suppBound a))
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), C⁻¹ * lpNormSeq p a ≤ normN n a :=
      hge.mono fun n hn ↦
        hnormN_lo n a fun k hk ↦ lt_of_lt_of_le (lt_suppBound_of_mem hk) (hn.trans (Nat.le_succ n))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hν₀_tendsto a) hev
  have hν₀_up : ∀ a, ν₀ a ≤ lpNormSeq p a := fun a ↦
    le_of_tendsto_of_tendsto' (hν₀_tendsto a) tendsto_const_nhds (fun n ↦ hnormN_up n a)
  -- Extract `(1 + ε / 2)`-equivalent ordered blocks in `ν₀`.
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  obtain ⟨w, hw_ne, hw_ord, hw_norm, hw_eq⟩ :=
    exists_lp_orderedBlock_of_equiv hp hC hm hε₀ ν₀ hν₀_zero hν₀_smul hν₀_tri hν₀_lo hν₀_up
  -- Pull back to a `𝒰`-large `n` via the finite net transfer.
  let δ : ℝ := min (1 / 2) (min ((ε - ε₀) / (2 + ε)) (((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < (ε - ε₀) / (2 + ε) := div_pos (by dsimp [ε₀]; linarith) (by linarith)
    have h2 : 0 < ((1 + ε₀)⁻¹ - (1 + ε)⁻¹) / 2 := by
      have : (1 + ε)⁻¹ < (1 + ε₀)⁻¹ :=
        (inv_lt_inv₀ (by linarith) (by linarith)).2 (by dsimp [ε₀]; linarith)
      linarith
    positivity
  let Sw : ℝ := ∑ j : Fin m, (lpNormSeq p (w j) + 1)
  let Bw : ℝ := Sw * (m : ℝ)
  have hBw_pos : 0 < Bw := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have j0 : Fin m := ⟨0, hm⟩
    have hSw : 0 < Sw := lt_of_lt_of_le (by linarith [lpNormSeq_nonneg (p := p) (w j0)])
      (Finset.single_le_sum (f := fun j : Fin m ↦ lpNormSeq p (w j) + 1)
        (fun i _ ↦ by linarith [lpNormSeq_nonneg (p := p) (w i)]) (Finset.mem_univ j0))
    positivity
  obtain ⟨F, hF⟩ := exists_lp_net_transfer hp.le hm hBw_pos hδ_pos
  let Nsupp : ℕ := Finset.univ.sup fun j : Fin m ↦ suppBound (w j)
  have hev_n : ∀ᶠ n in (𝒰 : Filter ℕ), Nsupp ≤ n + 1 ∧
      ∀ x ∈ F, |ν₀ (∑ j : Fin m, x j • w j) - normN n (∑ j : Fin m, x j • w j)| ≤ δ / 2 := by
    have hge : ∀ᶠ n in (𝒰 : Filter ℕ), Nsupp ≤ n := h𝒰 (Filter.eventually_ge_atTop Nsupp)
    refine (hge.mono fun n hn ↦ hn.trans (Nat.le_succ n)).and ?_
    rw [Filter.eventually_all_finset]
    intro x _
    exact (Metric.tendsto_nhds.1 (hν₀_tendsto (∑ j : Fin m, x j • w j)) (δ / 2)
      (half_pos hδ_pos)).mono fun n hn ↦ by
        rw [abs_sub_comm]; exact (Real.dist_eq _ _ ▸ hn).le
  obtain ⟨n, hn_supp, hn_net⟩ := 𝒰.nonempty_of_mem hev_n
  have hcomb_up : ∀ (μ : (ℕ →₀ ℝ) → ℝ),
      (∀ c a, μ (c • a) = |c| * μ a) → (∀ a b, μ (a + b) ≤ μ a + μ b) →
      (∀ a, μ a ≤ lpNormSeq p a) →
      ∀ b : Fin m → ℝ, μ (∑ j : Fin m, b j • w j) ≤ Bw * lpNormFin p b := by
    intro μ hvh hvt hvu b
    have htri_sum : ∀ (s : Finset (Fin m)),
        μ (∑ j ∈ s, b j • w j) ≤ ∑ j ∈ s, μ (b j • w j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : μ 0 = 0 := by simpa using hvh 0 0
        simp [h0]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        exact (hvt _ _).trans (add_le_add le_rfl ih)
    refine (htri_sum Finset.univ).trans ?_
    have hterm : ∀ j : Fin m, μ (b j • w j) ≤ Sw * lpNormFin p b := fun j ↦ by
      rw [hvh]
      have hbj : |b j| ≤ lpNormFin p b := by
        have h1 : |b j| ^ p ≤ ∑ i : Fin m, |b i| ^ p :=
          Finset.single_le_sum (f := fun i ↦ |b i| ^ p)
            (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j)
        calc |b j| = (|b j| ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ lpNormFin p b := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h1
              (by positivity)
      have hvj : μ (w j) ≤ Sw :=
        (hvu (w j)).trans ((le_add_of_nonneg_right zero_le_one).trans
          (Finset.single_le_sum (f := fun i : Fin m ↦ lpNormSeq p (w i) + 1)
            (fun i _ ↦ by linarith [lpNormSeq_nonneg (p := p) (w i)]) (Finset.mem_univ j)))
      have hv_nn : 0 ≤ μ (w j) := by
        have h0 : μ 0 = 0 := by simpa using hvh 0 0
        have := hvt (w j) (-(w j))
        have hneg : μ (-(w j)) = μ (w j) := by simpa using hvh (-1) (w j)
        rw [add_neg_cancel, h0, hneg] at this; linarith
      calc |b j| * μ (w j)
          ≤ lpNormFin p b * Sw := mul_le_mul hbj hvj hv_nn (lpNormFin_nonneg b)
        _ = Sw * lpNormFin p b := mul_comm _ _
    calc ∑ j : Fin m, μ (b j • w j)
        ≤ ∑ _j : Fin m, Sw * lpNormFin p b := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = Bw * lpNormFin p b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [Bw]; ring
  have hnormN_smul : ∀ c a, normN n (c • a) = |c| * normN n a := fun c a ↦ by
    change ν n (c • fun i : Fin (n + 1) ↦ a i.val) = |c| * ν n (fun i : Fin (n + 1) ↦ a i.val)
    exact hνsmul n c _
  have hnormN_tri : ∀ a b, normN n (a + b) ≤ normN n a + normN n b := fun a b ↦ by
    change ν n ((fun i : Fin (n + 1) ↦ a i.val) + (fun i : Fin (n + 1) ↦ b i.val)) ≤ _
    exact hνtri n _ _
  have happrox_n : ∀ b : Fin m → ℝ,
      |ν₀ (∑ j : Fin m, b j • w j) - normN n (∑ j : Fin m, b j • w j)| ≤
        δ * (∑ j : Fin m, |b j| ^ p) ^ (1 / p) :=
    hF (fun b ↦ ν₀ (∑ j, b j • w j)) (fun b ↦ normN n (∑ j, b j • w j))
      (fun c b ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hν₀_smul])
      (fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact hν₀_tri _ _)
      (hcomb_up ν₀ hν₀_smul hν₀_tri hν₀_up)
      (fun c b ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hnormN_smul])
      (fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact hnormN_tri _ _)
      (hcomb_up (normN n) hnormN_smul hnormN_tri (hnormN_up n))
      hn_net
  have hwj_eq : ∀ j : Fin m,
      ∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i = w j := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1_unit : ∀ j : Fin m,
      ν₀ (∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i) = 1 := fun j ↦ by
    rw [hwj_eq j, hw_norm j]
  obtain ⟨hs_pos, hnorm_eq⟩ := equiv_normalize_of_approx hp_pos hε₀ (by dsimp [ε₀]; linarith)
    hδ_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) h1_unit hw_eq happrox_n
  have hnw_pos : ∀ j : Fin m, 0 < normN n (w j) := fun j ↦ by
    have h := hs_pos j; rwa [hwj_eq j] at h
  let S : Fin m → Finset (Fin (n + 1)) := fun j ↦
    Finset.univ.filter fun i : Fin (n + 1) ↦ i.val ∈ (w j).support
  have hS_ne : ∀ j, (S j).Nonempty := fun j ↦ by
    obtain ⟨k, hk⟩ := hw_ne j
    have hk_lt : k < n + 1 := lt_of_lt_of_le (lt_of_lt_of_le (lt_suppBound_of_mem hk)
      (Finset.le_sup (f := fun j : Fin m ↦ suppBound (w j)) (Finset.mem_univ j))) hn_supp
    exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  have hS_ord : ∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ u ∈ S j₁, ∀ v ∈ S j₂, u < v :=
    fun _ _ hj _ hu _ hv ↦ hw_ord hj _ (Finset.mem_filter.1 hu).2 _ (Finset.mem_filter.1 hv).2
  let c : Fin (n + 1) → ℝ := fun i ↦
    ∑ j : Fin m, if i ∈ S j then (normN n (w j))⁻¹ * w j i.val else 0
  have hc_on : ∀ (j : Fin m) (i : Fin (n + 1)),
      i ∈ S j → c i = (normN n (w j))⁻¹ * w j i.val := fun j i hi ↦ by
    dsimp [c]
    rw [Finset.sum_eq_single j]
    · simp [hi]
    · intro j' _ hj'
      have hnotin : i ∉ S j' := fun hi' ↦ by
        rcases lt_or_gt_of_ne hj' with hlt | hgt
        · exact lt_irrefl i (hS_ord hlt _ hi' _ hi)
        · exact lt_irrefl i (hS_ord hgt _ hi _ hi')
      simp [hnotin]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hS_norm : ∀ j : Fin m, ν n (fun i ↦ if i ∈ S j then c i else 0) = 1 := fun j ↦ by
    have hfun : (fun i : Fin (n + 1) ↦ if i ∈ S j then c i else 0) =
        (normN n (w j))⁻¹ • (fun i : Fin (n + 1) ↦ w j i.val) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ S j
      · simp [hi, hc_on j i hi]
      · have hnot : i.val ∉ (w j).support := fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        simp [hi, Finsupp.notMem_support_iff.1 hnot]
    rw [hfun, hνsmul n, abs_of_pos (inv_pos.2 (hnw_pos j))]
    exact inv_mul_cancel₀ (hnw_pos j).ne'
  obtain ⟨b, hb_bad⟩ := hfail n S c hS_ne hS_ord hS_norm
  have hcomb_eq : ν n (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0) =
      normN n (∑ j : Fin m,
        (b j / normN n (∑ i : Fin m, (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) • w i)) •
          w j) := by
    dsimp [normN]
    congr 1
    ext i
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hwj_eq j, smul_apply, smul_eq_mul]
    by_cases hi : i ∈ S j
    · simp only [hi, ↓reduceIte, hc_on j i hi]
      ring
    · have hnot : i.val ∉ (w j).support := fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [hi, Finsupp.notMem_support_iff.1 hnot]
  have ⟨hlo, hhi⟩ := hnorm_eq b
  rw [← hcomb_eq] at hlo hhi
  dsimp only [lpNormFin] at hb_bad
  rcases hb_bad with hlt | hgt <;> linarith

end PaperLib

end
