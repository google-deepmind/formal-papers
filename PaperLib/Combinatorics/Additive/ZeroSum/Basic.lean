module

public import PaperLib.RingTheory.DedekindDomain.DavenportConstant
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card

import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.WellQuasiOrder

/-!
# Subset Davenport Constants, Multiplicity Synthesis, and Dickson Finiteness

This module develops subset and support-restricted zero-sum theory over additive commutative
monoids and additive abelian groups: index-permutation and injective-on-closure homomorphism
invariance, multiplicity-sequence synthesis and canonical sequence decomposition via
`seqOfMultiplicity`, primitive integer/rational relation-kernel minimality and $m_i = |r_i| / g$
classification (with torsion sharpness and non-primitive Cramer witnesses), and Dickson's lemma
finiteness, monotonicity, attainment, `ℕ∞` agreement, and $\mathbb{Z}$ benchmarks for
`subsetDavenportConst` and `supportDavenportConst`.

## Main declarations

- `PaperLib.Equiv.isZeroSumSeq_comp_iff`, `PaperLib.Equiv.splitsIntoTwoZeroSumSubseqs_comp_iff`,
  `PaperLib.Equiv.isMinimalZeroSumSeq_comp_iff`: index-bijection invariance.
- `PaperLib.AddMonoidHom.isZeroSumSeq_comp_iff_of_injOn_closure`,
  `PaperLib.AddMonoidHom.isMinimalZeroSumSeq_comp_iff_of_injOn_closure`: injective-on-closure
  invariance.
- `PaperLib.seqOfMultiplicity`, `PaperLib.sum_seqOfMultiplicity`,
  `PaperLib.isMinimalZeroSumSeq_seqOfMultiplicity_iff`,
  `PaperLib.exists_equiv_seqOfMultiplicity_of_range_eq`,
  `PaperLib.exists_equiv_seqOfMultiplicity_of_ncard_range`: multiplicity synthesis, cone minimality
  criterion, and canonical sequence decomposition.
- `PaperLib.isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel`,
  `PaperLib.eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel`,
  `PaperLib.eq_div_gcd_of_isMinimalZeroSumSeq_intKernel`: primitive kernel sufficiency and exact
  $m_i = |r_i| / g$ classification.
- `PaperLib.enatSubsetDavenportConst`, `PaperLib.subsetDavenportConst`,
  `PaperLib.enatSupportDavenportConst`, `PaperLib.supportDavenportConst`,
  `PaperLib.bddAbove_subsetMinimalZeroSumLengths_of_finite`,
  `PaperLib.exists_isMinimalZeroSumSeq_subsetDavenportConst`,
  `PaperLib.exists_isMinimalZeroSumSeq_supportDavenportConst`: subset Davenport constants and
  Dickson finiteness.

## References

* Benjamin Girard, Alain Plagne, *The Davenport constant of low-dimensional boxes*,
  arXiv:2610.16562 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section EquivInvariance

variable {G : Type*} [AddCommMonoid G] {m n : ℕ}

/-- Reindexing along `e : Fin m ≃ Fin n` preserves and reflects zero-sum sequences. -/
theorem Equiv.isZeroSumSeq_comp_iff (e : Fin m ≃ Fin n) {a : Fin n → G} :
    IsZeroSumSeq (a ∘ e) ↔ IsZeroSumSeq a := by
  simp only [isZeroSumSeq_iff, Function.comp_apply, e.sum_comp]

private lemma splitsIntoTwoZeroSumSubseqs_of_equiv (e : Fin m ≃ Fin n) {a : Fin n → G}
    (h : SplitsIntoTwoZeroSumSubseqs (a ∘ e)) : SplitsIntoTwoZeroSumSubseqs a := by
  rcases splitsIntoTwoZeroSumSubseqs_iff.mp h with ⟨I₁, I₂, hdisj, ⟨hne₁, hsum₁⟩, ⟨hne₂, hsum₂⟩⟩
  have hdisj' : Disjoint (I₁.map e.toEmbedding) (I₂.map e.toEmbedding) := by
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨i₂, hi₂, heq⟩
    exact hdisj hi₁ (e.injective heq ▸ hi₂)
  refine splitsIntoTwoZeroSumSubseqs_iff.mpr
    ⟨I₁.map e.toEmbedding, I₂.map e.toEmbedding, hdisj', ⟨hne₁.map, ?_⟩, ⟨hne₂.map, ?_⟩⟩
  · simpa [Finset.sum_map] using hsum₁
  · simpa [Finset.sum_map] using hsum₂

/-- Reindexing along `e : Fin m ≃ Fin n` preserves and reflects splitting into two disjoint
nonempty zero-sum subsequences. -/
theorem Equiv.splitsIntoTwoZeroSumSubseqs_comp_iff (e : Fin m ≃ Fin n) {a : Fin n → G} :
    SplitsIntoTwoZeroSumSubseqs (a ∘ e) ↔ SplitsIntoTwoZeroSumSubseqs a := by
  refine ⟨splitsIntoTwoZeroSumSubseqs_of_equiv e, fun h ↦ ?_⟩
  have hcomp : (a ∘ e) ∘ e.symm = a := funext fun j ↦ by simp
  exact splitsIntoTwoZeroSumSubseqs_of_equiv e.symm (hcomp.symm ▸ h)

/-- Reindexing along `e : Fin m ≃ Fin n` preserves and reflects minimal zero-sum sequences. -/
theorem Equiv.isMinimalZeroSumSeq_comp_iff (e : Fin m ≃ Fin n) {a : Fin n → G} :
    IsMinimalZeroSumSeq (a ∘ e) ↔ IsMinimalZeroSumSeq a := by
  rw [isMinimalZeroSumSeq_iff, isMinimalZeroSumSeq_iff, Equiv.isZeroSumSeq_comp_iff e,
    Equiv.splitsIntoTwoZeroSumSubseqs_comp_iff e]

end EquivInvariance

section InjOnClosureInvariance

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma sum_eq_zero_iff_of_injOn_closure (φ : G →+ H) {X : Set G} {ℓ : ℕ} {a : Fin ℓ → G}
    (haX : Set.range a ⊆ X) (hφ : Set.InjOn φ (AddSubgroup.closure X)) (I : Finset (Fin ℓ)) :
    ∑ i ∈ I, φ (a i) = 0 ↔ ∑ i ∈ I, a i = 0 := by
  have hmem : ∑ i ∈ I, a i ∈ AddSubgroup.closure X :=
    sum_mem fun i _ ↦ AddSubgroup.subset_closure (haX ⟨i, rfl⟩)
  rw [← map_sum, ← map_zero φ, hφ.eq_iff hmem (zero_mem _)]

/-- An additive homomorphism `φ : G →+ H` injective on `AddSubgroup.closure X` preserves and
reflects zero-sum sequences supported in `X`. -/
theorem AddMonoidHom.isZeroSumSeq_comp_iff_of_injOn_closure (φ : G →+ H) {X : Set G} {ℓ : ℕ}
    {a : Fin ℓ → G} (haX : Set.range a ⊆ X) (hφ : Set.InjOn φ (AddSubgroup.closure X)) :
    IsZeroSumSeq (φ ∘ a) ↔ IsZeroSumSeq a := by
  simpa only [isZeroSumSeq_iff, Function.comp_apply] using
    sum_eq_zero_iff_of_injOn_closure φ haX hφ Finset.univ

/-- An additive homomorphism `φ : G →+ H` injective on `AddSubgroup.closure X` preserves and
reflects minimal zero-sum sequences supported in `X`. -/
theorem AddMonoidHom.isMinimalZeroSumSeq_comp_iff_of_injOn_closure (φ : G →+ H) {X : Set G}
    {ℓ : ℕ} {a : Fin ℓ → G} (haX : Set.range a ⊆ X) (hφ : Set.InjOn φ (AddSubgroup.closure X)) :
    IsMinimalZeroSumSeq (φ ∘ a) ↔ IsMinimalZeroSumSeq a := by
  simp only [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero,
    AddMonoidHom.isZeroSumSeq_comp_iff_of_injOn_closure φ haX hφ, Function.comp_apply,
    sum_eq_zero_iff_of_injOn_closure φ haX hφ]

end InjOnClosureInvariance

section MultiplicitySynthesis

/-- Synthesizes a finite sequence of length `∑ i, m i` repeating each `v i` consecutively `m i`
times along `finSigmaFinEquiv`. -/
@[expose] def seqOfMultiplicity {G : Type*} {k : ℕ} (v : Fin k → G) (m : Fin k → ℕ) :
    Fin (∑ i, m i) → G :=
  fun r ↦ v (finSigmaFinEquiv.symm r).1

/-- Explicit definition of `seqOfMultiplicity`. -/
theorem seqOfMultiplicity_def {G : Type*} {k : ℕ} (v : Fin k → G) (m : Fin k → ℕ) :
    seqOfMultiplicity v m = fun r ↦ v (finSigmaFinEquiv.symm r).1 := rfl

/-- Pointwise evaluation of `seqOfMultiplicity` via `finSigmaFinEquiv.symm`. -/
theorem seqOfMultiplicity_apply {G : Type*} {k : ℕ} (v : Fin k → G) (m : Fin k → ℕ)
    (r : Fin (∑ i, m i)) : seqOfMultiplicity v m r = v (finSigmaFinEquiv.symm r).1 := rfl

@[simp, grind =]
theorem seqOfMultiplicity_finSigmaFinEquiv {G : Type*} {k : ℕ} (v : Fin k → G) (m : Fin k → ℕ)
    (p : (i : Fin k) × Fin (m i)) :
    seqOfMultiplicity v m (finSigmaFinEquiv p) = v p.1 := by
  simp [seqOfMultiplicity_apply]

/-- The sum of `seqOfMultiplicity v m` equals `∑ i, m i • v i`. -/
@[simp]
theorem sum_seqOfMultiplicity {G : Type*} [AddCommMonoid G] {k : ℕ}
    (v : Fin k → G) (m : Fin k → ℕ) :
    ∑ r, seqOfMultiplicity v m r = ∑ i, m i • v i := by
  rw [← finSigmaFinEquiv.sum_comp]; simp [Fintype.sum_sigma]

/-- `seqOfMultiplicity v m` is zero-sum iff `∑ i, m i • v i = 0`. -/
@[grind =]
theorem isZeroSumSeq_seqOfMultiplicity_iff {G : Type*} [AddCommMonoid G] {k : ℕ}
    {v : Fin k → G} {m : Fin k → ℕ} :
    IsZeroSumSeq (seqOfMultiplicity v m) ↔ ∑ i, m i • v i = 0 := by
  rw [isZeroSumSeq_iff, sum_seqOfMultiplicity]

/-- Every term of `seqOfMultiplicity v m` belongs to `Set.range v`. -/
theorem range_seqOfMultiplicity_subset {G : Type*} {k : ℕ} (v : Fin k → G) (m : Fin k → ℕ) :
    Set.range (seqOfMultiplicity v m) ⊆ Set.range v := by
  rintro _ ⟨r, rfl⟩; exact ⟨(finSigmaFinEquiv.symm r).1, rfl⟩

/-- When `∀ i, 1 ≤ m i`, `Set.range (seqOfMultiplicity v m) = Set.range v`. -/
theorem range_seqOfMultiplicity {G : Type*} {k : ℕ} (v : Fin k → G) {m : Fin k → ℕ}
    (hm : ∀ i, 1 ≤ m i) : Set.range (seqOfMultiplicity v m) = Set.range v := by
  refine Set.Subset.antisymm (range_seqOfMultiplicity_subset v m) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩, seqOfMultiplicity_finSigmaFinEquiv v m _⟩

/-- When `v` is injective and `∀ i, 1 ≤ m i`, `(Set.range (seqOfMultiplicity v m)).ncard = k`. -/
theorem ncard_range_seqOfMultiplicity {G : Type*} {k : ℕ} {v : Fin k → G} {m : Fin k → ℕ}
    (hv : Function.Injective v) (hm : ∀ i, 1 ≤ m i) :
    (Set.range (seqOfMultiplicity v m)).ncard = k := by
  rw [range_seqOfMultiplicity v hm, Set.ncard_range_of_injective hv, Nat.card_fin]

private lemma sum_finset_eq_sum_block_fiber {M : Type*} [AddCommMonoid M] {k : ℕ}
    {m : Fin k → ℕ} (I : Finset (Fin (∑ i, m i))) (f : Fin (∑ i, m i) → M) :
    ∑ r ∈ I, f r =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin (m i) ↦ finSigmaFinEquiv ⟨i, j⟩ ∈ I),
        f (finSigmaFinEquiv ⟨i, j⟩) := by
  have hsum : ∑ r : Fin (∑ i, m i), (if r ∈ I then f r else 0) = ∑ r ∈ I, f r := by simp
  rw [← hsum, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_filter]

private lemma card_filter_lt_of_le {m c : ℕ} (hc : c ≤ m) :
    (Finset.univ.filter (fun j : Fin m ↦ j.val < c)).card = c := by
  have hmap : (Finset.univ : Finset (Fin c)).map (Fin.castLEEmb hc) =
      Finset.univ.filter (fun j : Fin m ↦ j.val < c) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Finset.mem_filter]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]

/-- Over an additive abelian group, `seqOfMultiplicity v m` is minimal zero-sum if and only if
`∑ i, m i • v i = 0` and `m` is coordinatewise minimal among nonzero nonnegative kernel vectors. -/
theorem isMinimalZeroSumSeq_seqOfMultiplicity_iff {G : Type*} [AddCommGroup G] {k : ℕ}
    {v : Fin k → G} {m : Fin k → ℕ} :
    IsMinimalZeroSumSeq (seqOfMultiplicity v m) ↔
      ∑ i, m i • v i = 0 ∧
        ∀ c : Fin k → ℕ, (∀ i, c i ≤ m i) → (∃ i, 0 < c i) → ∑ i, c i • v i = 0 → c = m := by
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero, isZeroSumSeq_seqOfMultiplicity_iff]
  refine and_congr_right fun _ ↦
    ⟨fun hmin c hc_le ⟨i₀, hi₀⟩ hc_sum ↦ ?_, fun hmin I hne hIsum ↦ ?_⟩
  · let S : Finset ((i : Fin k) × Fin (m i)) := Finset.univ.filter (fun p ↦ p.2.val < c p.1)
    let I : Finset (Fin (∑ i, m i)) := S.map finSigmaFinEquiv.toEmbedding
    have hfiber : ∀ i : Fin k,
        Finset.univ.filter (fun j : Fin (m i) ↦ finSigmaFinEquiv ⟨i, j⟩ ∈ I) =
          Finset.univ.filter (fun j : Fin (m i) ↦ j.val < c i) := fun i ↦ by ext j; simp [I, S]
    have hIcard : I.card = ∑ i, c i := by
      have h1 := sum_finset_eq_sum_block_fiber I (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hfiber] at h1
      exact h1.trans (Finset.sum_congr rfl fun i _ ↦ card_filter_lt_of_le (hc_le i))
    have hpos_sum : 0 < ∑ i, c i :=
      lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hIsum : ∑ r ∈ I, seqOfMultiplicity v m r = 0 := by
      rw [sum_finset_eq_sum_block_fiber]
      simp only [seqOfMultiplicity_finSigmaFinEquiv, hfiber, Finset.sum_const]
      rw [← hc_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [card_filter_lt_of_le (hc_le i)]
    have huniv := hmin I (Finset.card_pos.mp (hIcard ▸ hpos_sum)) hIsum
    have hsum_eq : ∑ i, c i = ∑ i, m i := by
      rw [← hIcard, huniv, Finset.card_univ, Fintype.card_fin]
    funext i
    exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hc_le j).mp hsum_eq i (Finset.mem_univ i)
  · let c : Fin k → ℕ :=
      fun i ↦ (Finset.univ.filter (fun j : Fin (m i) ↦ finSigmaFinEquiv ⟨i, j⟩ ∈ I)).card
    have hc_le : ∀ i, c i ≤ m i := fun i ↦ (Finset.card_le_univ _).trans (by simp)
    have hIcard : I.card = ∑ i, c i := by
      simpa [c] using sum_finset_eq_sum_block_fiber I (fun _ ↦ (1 : ℕ))
    have hc_pos : ∃ i, 0 < c i := by
      by_contra! hall
      have hzero : ∑ i, c i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hall i)
      exact (Finset.card_pos.mpr hne).ne' (hIcard.trans hzero)
    have hc_sum : ∑ i, c i • v i = 0 := by
      have h1 := sum_finset_eq_sum_block_fiber I (seqOfMultiplicity v m)
      simp only [seqOfMultiplicity_finSigmaFinEquiv, Finset.sum_const] at h1
      exact h1.symm.trans hIsum
    have hcm : c = m := hmin c hc_le hc_pos hc_sum
    exact Finset.eq_univ_of_card I (by simp [hIcard, hcm])

/-- Any finite sequence `a : Fin ℓ → G` with `Set.range a = Set.range v` for injective
`v : Fin k → G` decomposes up to reindexing as `seqOfMultiplicity v m` with `∀ i, 1 ≤ m i`. -/
theorem exists_equiv_seqOfMultiplicity_of_range_eq {G : Type*} {k ℓ : ℕ} {v : Fin k → G}
    (hv : Function.Injective v) {a : Fin ℓ → G} (hrange : Set.range a = Set.range v) :
    ∃ (m : Fin k → ℕ) (e : Fin ℓ ≃ Fin (∑ i, m i)),
      (∀ i, 1 ≤ m i) ∧ ∀ r, a r = seqOfMultiplicity v m (e r) := by
  classical
  let F : Fin k → Finset (Fin ℓ) := fun i ↦ Finset.univ.filter (fun r : Fin ℓ ↦ a r = v i)
  let m : Fin k → ℕ := fun i ↦ (F i).card
  have hm : ∀ i, 1 ≤ m i := fun i ↦ by
    rcases hrange.symm.subset (Set.mem_range_self i) with ⟨r, hr⟩
    exact Finset.card_pos.mpr ⟨r, by simp [F, hr]⟩
  have hex : ∀ r : Fin ℓ, ∃ i : Fin k, v i = a r := fun r ↦ hrange.subset (Set.mem_range_self r)
  let idx : Fin ℓ → Fin k := fun r ↦ Classical.choose (hex r)
  have hidx : ∀ r : Fin ℓ, v (idx r) = a r := fun r ↦ Classical.choose_spec (hex r)
  let e₁ : Fin ℓ ≃ (i : Fin k) × {r : Fin ℓ // r ∈ F i} :=
    { toFun := fun r ↦ ⟨idx r, ⟨r, by simp [F, hidx r]⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, ⟨r, hr⟩⟩ ↦ by
        have hi : idx r = i := hv ((hidx r).trans (by simpa [F] using hr))
        cases hi; rfl }
  let e₂ : ∀ i : Fin k, {r : Fin ℓ // r ∈ F i} ≃ Fin (m i) :=
    fun i ↦ Fintype.equivFinOfCardEq (Fintype.card_coe (F i))
  let e : Fin ℓ ≃ Fin (∑ i, m i) := (e₁.trans (Equiv.sigmaCongrRight e₂)).trans finSigmaFinEquiv
  refine ⟨m, e, hm, fun r ↦ ?_⟩
  change a r = seqOfMultiplicity v m (finSigmaFinEquiv ⟨idx r, e₂ (idx r) ⟨r, _⟩⟩)
  rw [seqOfMultiplicity_finSigmaFinEquiv, hidx r]

/-- Any finite sequence `a : Fin ℓ → G` with `(Set.range a).ncard = k` decomposes up to index
bijection as `seqOfMultiplicity v m` for injective `v : Fin k → G` and positive `m`. -/
theorem exists_equiv_seqOfMultiplicity_of_ncard_range {G : Type*} {k ℓ : ℕ} {a : Fin ℓ → G}
    (hcard : (Set.range a).ncard = k) :
    ∃ (v : Fin k → G) (m : Fin k → ℕ) (e : Fin ℓ ≃ Fin (∑ i, m i)),
      Function.Injective v ∧ Set.range v = Set.range a ∧
        (∀ i, 1 ≤ m i) ∧ ∀ r, a r = seqOfMultiplicity v m (e r) := by
  classical
  cases nonempty_fintype (Set.range a)
  have hfin_card : Fintype.card (Set.range a) = k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  let ev : Fin k ≃ Set.range a := (Fintype.equivFinOfCardEq hfin_card).symm
  let v : Fin k → G := fun i ↦ (ev i).val
  have hv : Function.Injective v := Subtype.val_injective.comp ev.injective
  have hrange_v : Set.range v = Set.range a := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (ev i).property, fun hx ↦ ⟨ev.symm ⟨x, hx⟩, by simp [v]⟩⟩
  obtain ⟨m, e, hm, ha⟩ := exists_equiv_seqOfMultiplicity_of_range_eq hv hrange_v.symm
  exact ⟨v, m, e, hv, hrange_v, hm, ha⟩

end MultiplicitySynthesis

section PrimitiveKernel

private lemma int_eq_mul_div_gcd_of_rat_prop {k : ℕ} {r c : Fin k → ℤ} {s t : ℤ} (hs : s ≠ 0)
    (hprop : ∀ i, s * c i = t * r i) :
    let g : ℕ := (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs)
    ∃ q : ℤ, ∀ i, c i = q * (r i / (g : ℤ)) := by
  intro g
  obtain ⟨u, s₀, t₀, hu_pos, hcop, hs_eq, ht_eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left t hs)
  have hu_ne : (u : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hs (by simp [hs_eq, h0])
  have hprop₀ : ∀ i, s₀ * c i = t₀ * r i := fun i ↦ by
    refine mul_right_cancel₀ hu_ne ?_
    rw [mul_right_comm s₀, ← hs_eq, hprop i, ht_eq, mul_right_comm t₀]
  have hdvd_each : ∀ i ∈ (Finset.univ : Finset (Fin k)), s₀.natAbs ∣ (r i).natAbs := by
    intro i _
    have habs : s₀.natAbs * (c i).natAbs = t₀.natAbs * (r i).natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul, hprop₀ i]
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨(c i).natAbs, habs.symm⟩
  have hdvd_g_int : s₀ ∣ (g : ℤ) :=
    Int.natAbs_dvd_natAbs.mp (by simpa using Finset.dvd_gcd hdvd_each)
  rcases hdvd_g_int with ⟨w, hw⟩
  refine ⟨t₀ * w, fun i ↦ ?_⟩
  set r' : ℤ := r i / (g : ℤ)
  have hg_dvd_ri : (g : ℤ) ∣ r i :=
    Int.natAbs_dvd_natAbs.mp (by simpa using Finset.gcd_dvd (Finset.mem_univ i))
  have hri_eq : r i = (g : ℤ) * r' := (Int.mul_ediv_cancel' hg_dvd_ri).symm
  refine mul_left_cancel₀ hs₀_ne ?_
  calc
    s₀ * c i = t₀ * ((g : ℤ) * r') := by rw [hprop₀ i, hri_eq]
    _ = t₀ * ((s₀ * w) * r') := by rw [hw]
    _ = s₀ * ((t₀ * w) * r') := by rw [← mul_assoc, mul_left_comm t₀ s₀ w, mul_assoc s₀]

/-- If `r : Fin k → ℤ` has strictly positive entries and generates the `ℤ`-linear relation kernel
of `v`, then `seqOfMultiplicity v (fun i ↦ (r i).natAbs)` is a minimal zero-sum sequence. -/
theorem isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel {G : Type*} [AddCommGroup G]
    {k : ℕ} {v : Fin k → G} {r : Fin k → ℤ} (hr : ∀ i, 0 < r i)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r i) :
    IsMinimalZeroSumSeq (seqOfMultiplicity v (fun i ↦ (r i).natAbs)) := by
  let m : Fin k → ℕ := fun i ↦ (r i).natAbs
  have hm_cast : ∀ i, (m i : ℤ) = r i := fun i ↦ Int.natAbs_of_nonneg (hr i).le
  rw [isMinimalZeroSumSeq_seqOfMultiplicity_iff]
  refine ⟨?_, fun c hc_le ⟨j, hj⟩ hc_sum ↦ ?_⟩
  · have h0 : ∑ i, (m i : ℤ) • v i = 0 :=
      (hker (fun i ↦ (m i : ℤ))).mpr ⟨1, fun i ↦ by simp [hm_cast]⟩
    simpa [natCast_zsmul] using h0
  · obtain ⟨t, ht⟩ := (hker (fun i ↦ (c i : ℤ))).mp (by simpa [natCast_zsmul] using hc_sum)
    have ht_pos : 0 < t :=
      pos_of_mul_pos_left ((Nat.cast_pos.mpr hj).trans_eq (ht j)) (hr j).le
    have ht_le : t ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (hr j)
      rw [← ht j, one_mul, ← hm_cast j]; exact Nat.cast_le.mpr (hc_le j)
    have ht_one : t = 1 := le_antisymm ht_le ht_pos
    funext i
    exact Nat.cast_injective (by rw [ht i, ht_one, one_mul, hm_cast i])

/-- If `r : Fin k → ℤ` has strictly positive entries, gcd `1`, and generates the rational relation
kernel of `v`, then `seqOfMultiplicity v (fun i ↦ (r i).natAbs)` is minimal zero-sum. -/
theorem isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_ratKernel {G : Type*} [AddCommGroup G]
    {k : ℕ} {v : Fin k → G} {r : Fin k → ℤ} (hr : ∀ i, 0 < r i)
    (hgcd : (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs) = 1)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ s t : ℤ, s ≠ 0 ∧ ∀ i, s * c i = t * r i) :
    IsMinimalZeroSumSeq (seqOfMultiplicity v (fun i ↦ (r i).natAbs)) := by
  refine isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel hr fun c ↦ ?_
  rw [hker c]
  refine ⟨fun ⟨s, t, hs, hst⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨1, t, one_ne_zero, fun i ↦ by simp [ht i]⟩⟩
  obtain ⟨q, hq⟩ := int_eq_mul_div_gcd_of_rat_prop hs hst
  exact ⟨q, fun i ↦ by simpa [hgcd] using hq i⟩

private lemma eq_div_gcd_aux_of_pos_q {G : Type*} [AddCommGroup G] {k : ℕ} {v : Fin k → G}
    {r : Fin k → ℤ} {m : Fin k → ℕ} {g : ℕ} {q : ℤ} {i₀ : Fin k} (hi₀ : r i₀ ≠ 0)
    (hg_pos : 0 < g) (hdvd : ∀ i, g ∣ (r i).natAbs) (hq_pos : 0 < q)
    (hq : ∀ i, (m i : ℤ) = q * (r i / (g : ℤ))) (hm : ∀ i, 1 ≤ m i)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ s t : ℤ, s ≠ 0 ∧ ∀ i, s * c i = t * r i)
    (hm_min : ∀ c : Fin k → ℕ, (∀ i, c i ≤ m i) → (∃ i, 0 < c i) → ∑ i, c i • v i = 0 → c = m) :
    (∀ i, 0 < r i) ∧ (∀ i, m i = (r i).natAbs / g) ∧ g * ∑ i, m i = ∑ i, (r i).natAbs := by
  let r' : Fin k → ℤ := fun i ↦ r i / (g : ℤ)
  have hr_eq : ∀ i, r i = (g : ℤ) * r' i := fun i ↦
    (Int.mul_ediv_cancel' (Int.natAbs_dvd_natAbs.mp (by simpa using hdvd i))).symm
  have hr'_abs : ∀ i, (r' i).natAbs = (r i).natAbs / g := fun i ↦ by
    have habs : (r i).natAbs = g * (r' i).natAbs := by
      rw [hr_eq i, Int.natAbs_mul, Int.natAbs_natCast]
    rw [habs, Nat.mul_div_right _ hg_pos]
  have hr'_pos : ∀ i, 0 < r' i := fun i ↦
    pos_of_mul_pos_right ((Nat.cast_pos.mpr (hm i)).trans_eq (hq i)) hq_pos.le
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by
    rw [hr_eq i]; exact mul_pos (Nat.cast_pos.mpr hg_pos) (hr'_pos i)
  let c : Fin k → ℕ := fun i ↦ (r i).natAbs / g
  have hc_cast : ∀ i, (c i : ℤ) = r' i := fun i ↦ by
    simpa [c, hr'_abs i] using Int.natAbs_of_nonneg (hr'_pos i).le
  have hc_le : ∀ i, c i ≤ m i := fun i ↦ Nat.cast_le (α := ℤ).mp <| by
    rw [hc_cast i, hq i]; simpa using mul_le_mul_of_nonneg_right hq_pos (hr'_pos i).le
  have hc_pos : ∃ i, 0 < c i := ⟨i₀, by
    change 0 < (r i₀).natAbs / g
    rw [← hr'_abs i₀, Int.natAbs_pos]
    exact fun h0 ↦ hi₀ (by simp [hr_eq i₀, h0])⟩
  have hc_zsum : ∑ i, (c i : ℤ) • v i = 0 :=
    (hker _).mpr ⟨(g : ℤ), 1, Nat.cast_ne_zero.mpr hg_pos.ne',
      fun i ↦ by rw [hc_cast i, hr_eq i, one_mul]⟩
  have hc_eq_m : c = m := hm_min c hc_le hc_pos (by simpa [natCast_zsmul] using hc_zsum)
  have hm_eq : ∀ i, m i = (r i).natAbs / g := fun i ↦ (congrFun hc_eq_m i).symm
  refine ⟨hr_pos, hm_eq, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_eq i, Nat.mul_div_cancel' (hdvd i)]

/-- Classification of minimal zero-sum multiplicity vectors for a nonzero homogeneous rational
relation kernel generator `r : Fin k → ℤ`: setting
`g = (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs)`, one has `0 < g`, strict sign
uniformity of `r`, `g ∣ (r i).natAbs`, `m i = (r i).natAbs / g`, and
`g * ∑ i, m i = ∑ i, (r i).natAbs`. -/
theorem eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel {G : Type*} [AddCommGroup G] {k : ℕ}
    {v : Fin k → G} {r : Fin k → ℤ} (hr_ne : r ≠ 0)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ s t : ℤ, s ≠ 0 ∧ ∀ i, s * c i = t * r i)
    {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) (hmin : IsMinimalZeroSumSeq (seqOfMultiplicity v m)) :
    let g : ℕ := (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs)
    0 < g ∧ ((∀ i, 0 < r i) ∨ (∀ i, r i < 0)) ∧ (∀ i, g ∣ (r i).natAbs) ∧
      (∀ i, m i = (r i).natAbs / g) ∧ g * ∑ i, m i = ∑ i, (r i).natAbs := by
  intro g
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr_ne
  have hdvd : ∀ i, g ∣ (r i).natAbs := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦
    hi₀ (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (hg0 ▸ hdvd i₀)))
  obtain ⟨hm_sum, hm_min⟩ := isMinimalZeroSumSeq_seqOfMultiplicity_iff.mp hmin
  obtain ⟨s, t, hs, hst⟩ := (hker (fun i ↦ (m i : ℤ))).mp (by simpa [natCast_zsmul] using hm_sum)
  obtain ⟨q, hq⟩ := int_eq_mul_div_gcd_of_rat_prop hs hst
  have hq_ne : q ≠ 0 := fun hq0 ↦ (Nat.cast_pos (α := ℤ).mpr (hm i₀)).ne' (by simp [hq i₀, hq0])
  rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
  · have hker_neg : ∀ c : Fin k → ℤ,
        ∑ i, c i • v i = 0 ↔ ∃ s t : ℤ, s ≠ 0 ∧ ∀ i, s * c i = t * (-r i) := fun c ↦ by
      rw [hker c]
      exact ⟨fun ⟨s, t, hs, h⟩ ↦ ⟨s, -t, hs, fun i ↦ by simpa using h i⟩,
        fun ⟨s, t, hs, h⟩ ↦ ⟨s, -t, hs, fun i ↦ by simpa using h i⟩⟩
    have hq_neg' : ∀ i, (m i : ℤ) = (-q) * ((-r i) / (g : ℤ)) := fun i ↦ by
      have hg_ri : (g : ℤ) ∣ r i := Int.natAbs_dvd_natAbs.mp (by simpa using hdvd i)
      rw [Int.neg_ediv_of_dvd hg_ri, neg_mul_neg, ← hq i]
    obtain ⟨hr_neg_pos, hm_eq, hmul⟩ := eq_div_gcd_aux_of_pos_q (neg_ne_zero.mpr hi₀) hg_pos
      (fun i ↦ by simpa using hdvd i) (neg_pos.mpr hq_neg) hq_neg' hm hker_neg hm_min
    exact ⟨hg_pos, Or.inr (fun i ↦ neg_pos.mp (hr_neg_pos i)), hdvd,
      fun i ↦ by simpa using hm_eq i, by simpa using hmul⟩
  · obtain ⟨hr_pos, hm_eq, hmul⟩ :=
      eq_div_gcd_aux_of_pos_q hi₀ hg_pos hdvd hq_pos hq hm hker hm_min
    exact ⟨hg_pos, Or.inl hr_pos, hdvd, hm_eq, hmul⟩

/-- Exact length formula `∑ i, m i = (∑ i, (r i).natAbs) / g` over a one-dimensional rational
relation kernel. -/
theorem sum_eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel {G : Type*} [AddCommGroup G] {k : ℕ}
    {v : Fin k → G} {r : Fin k → ℤ} (hr_ne : r ≠ 0)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ s t : ℤ, s ≠ 0 ∧ ∀ i, s * c i = t * r i)
    {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) (hmin : IsMinimalZeroSumSeq (seqOfMultiplicity v m)) :
    ∑ i, m i =
      (∑ i, (r i).natAbs) / (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs) := by
  obtain ⟨hg_pos, _, _, _, hmul⟩ :=
    eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel hr_ne hker hm hmin
  rw [← hmul, Nat.mul_div_right _ hg_pos]

/-- Classification of minimal zero-sum multiplicity vectors over a torsion-free additive abelian
group `G` when `r : Fin k → ℤ` (`r ≠ 0`) generates the `ℤ`-linear relation kernel of `v`. -/
theorem eq_div_gcd_of_isMinimalZeroSumSeq_intKernel {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] {k : ℕ} {v : Fin k → G} {r : Fin k → ℤ} (hr_ne : r ≠ 0)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r i)
    {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) (hmin : IsMinimalZeroSumSeq (seqOfMultiplicity v m)) :
    let g : ℕ := (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs)
    0 < g ∧ ((∀ i, 0 < r i) ∨ (∀ i, r i < 0)) ∧ (∀ i, g ∣ (r i).natAbs) ∧
      (∀ i, m i = (r i).natAbs / g) ∧ g * ∑ i, m i = ∑ i, (r i).natAbs := by
  refine eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel hr_ne (fun c ↦ ?_) hm hmin
  refine ⟨fun hc ↦ ?_, fun ⟨s, t, hs, hst⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (hker c).mp hc
    exact ⟨1, t, one_ne_zero, fun i ↦ by simp [ht i]⟩
  · have hsc : ∑ i, (s * c i) • v i = 0 := (hker (fun i ↦ s * c i)).mpr ⟨t, hst⟩
    have hsmul : s • ∑ i, c i • v i = 0 := by
      have hmap := map_sum (zsmulAddGroupHom (α := G) s) (fun i ↦ c i • v i) Finset.univ
      exact hmap.trans (by simpa [mul_smul] using hsc)
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hs).mp hsmul

/-- Exact length formula `∑ i, m i = (∑ i, (r i).natAbs) / g` over a torsion-free additive abelian
group with integer-kernel generator `r`. -/
theorem sum_eq_div_gcd_of_isMinimalZeroSumSeq_intKernel {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] {k : ℕ} {v : Fin k → G} {r : Fin k → ℤ} (hr_ne : r ≠ 0)
    (hker : ∀ c : Fin k → ℤ, ∑ i, c i • v i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r i)
    {m : Fin k → ℕ} (hm : ∀ i, 1 ≤ m i) (hmin : IsMinimalZeroSumSeq (seqOfMultiplicity v m)) :
    ∑ i, m i =
      (∑ i, (r i).natAbs) / (Finset.univ : Finset (Fin k)).gcd (fun i ↦ (r i).natAbs) := by
  obtain ⟨hg_pos, _, _, _, hmul⟩ :=
    eq_div_gcd_of_isMinimalZeroSumSeq_intKernel hr_ne hker hm hmin
  rw [← hmul, Nat.mul_div_right _ hg_pos]

/-- Sharpness witness for `[IsAddTorsionFree G]` in `eq_div_gcd_of_isMinimalZeroSumSeq_intKernel`:
in `G = ZMod 2`, `v = ![1]`, `r = ![2]`, and `m = ![2]` satisfy the integer-kernel hypothesis and
minimality, whereas `m 0 = 2 ≠ (r 0).natAbs / g = 1`. -/
theorem exists_torsion_counterexample_intKernel_div_gcd :
    ∃ (G : Type) (_ : AddCommGroup G) (v : Fin 1 → G) (r : Fin 1 → ℤ) (m : Fin 1 → ℕ),
      r ≠ 0 ∧ (∀ c : Fin 1 → ℤ, ∑ i, c i • v i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r i) ∧
        (∀ i, 1 ≤ m i) ∧ IsMinimalZeroSumSeq (seqOfMultiplicity v m) ∧
        m 0 ≠ (r 0).natAbs / (Finset.univ : Finset (Fin 1)).gcd (fun i ↦ (r i).natAbs) := by
  refine ⟨ZMod 2, inferInstance, ![(1 : ZMod 2)], ![(2 : ℤ)], ![(2 : ℕ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h20 : (2 : ℤ) = 0 := congrFun h0 0
    omega
  · intro c
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, zsmul_one]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun i ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, by simpa [mul_comm] using ht 0⟩⟩
    fin_cases i; simpa [mul_comm] using ht
  · intro i; fin_cases i; decide
  · rw [isMinimalZeroSumSeq_seqOfMultiplicity_iff]
    refine ⟨by decide, fun c hc_le ⟨i₀, hi₀⟩ hc_sum ↦ ?_⟩
    fin_cases i₀
    have hle2 : c 0 ≤ 2 := hc_le 0
    have hpos0 : 0 < c 0 := hi₀
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, nsmul_eq_mul, mul_one] at hc_sum
    rcases (by omega : c 0 = 1 ∨ c 0 = 2) with hc1 | hc2
    · rw [hc1] at hc_sum; exact absurd hc_sum (by decide)
    · funext i; fin_cases i; exact hc2
  · decide

/-- Non-vacuity witness on `Fin 2 → ℤ` for `eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel` with
non-unit minor gcd `g = 4 > 1`. -/
theorem exists_nonprimitive_ratKernel_isMinimalZeroSumSeq :
    ∃ (v : Fin 3 → Fin 2 → ℤ) (r : Fin 3 → ℤ) (m : Fin 3 → ℕ),
      r ≠ 0 ∧ (Finset.univ : Finset (Fin 3)).gcd (fun i ↦ (r i).natAbs) = 4 ∧
        (∀ c : Fin 3 → ℤ, ∑ i, c i • v i = 0 ↔ ∃ s t : ℤ, s ≠ 0 ∧ ∀ i, s * c i = t * r i) ∧
        (∀ i, 1 ≤ m i) ∧ IsMinimalZeroSumSeq (seqOfMultiplicity v m) := by
  let v : Fin 3 → Fin 2 → ℤ := ![![2, 2], ![-2, 0], ![0, -2]]
  let r : Fin 3 → ℤ := ![4, 4, 4]
  let r₁ : Fin 3 → ℤ := ![1, 1, 1]
  have hsum_iff : ∀ c : Fin 3 → ℤ, ∑ i, c i • v i = 0 ↔ c 0 = c 1 ∧ c 0 = c 2 := fun c ↦ by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  refine ⟨v, r, fun i ↦ (r₁ i).natAbs, fun h0 ↦ by have h4 : (4 : ℤ) = 0 := congrFun h0 0; omega,
    by decide, fun c ↦ ?_, fun i ↦ by fin_cases i <;> decide, ?_⟩
  · rw [hsum_iff c]
    refine ⟨fun ⟨h01, h02⟩ ↦ ⟨4, c 0, by decide, fun i ↦ by fin_cases i <;> simp [r] <;> omega⟩,
      fun ⟨s, t, hs, hst⟩ ↦ ?_⟩
    have h0 := hst 0; have h1 := hst 1; have h2 := hst 2
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact ⟨mul_left_cancel₀ hs (h0.trans h1.symm), mul_left_cancel₀ hs (h0.trans h2.symm)⟩
  · refine isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel (v := v) (r := r₁)
      (fun i ↦ by fin_cases i <;> decide) fun c ↦ ?_
    rw [hsum_iff c]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨c 0, fun i ↦ by fin_cases i <;> simp [r₁] <;> omega⟩,
      fun ⟨t, ht⟩ ↦ ?_⟩
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    simp [r₁] at h0 h1 h2; omega

end PrimitiveKernel

section SubsetDavenportDefs

variable {G : Type*} [AddCommMonoid G]

/-- The *extended subset Davenport constant* $\mathsf{D}_\infty(X) \in \mathbb{N}_\infty$, defined
as the supremum in `ℕ∞` of positive lengths of minimal zero-sum sequences supported in `X`. -/
@[expose] noncomputable def enatSubsetDavenportConst (X : Set G) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) ''
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a})

/-- Explicit definition of `enatSubsetDavenportConst`. -/
theorem enatSubsetDavenportConst_def (X : Set G) : enatSubsetDavenportConst X =
    sSup ((Nat.cast : ℕ → ℕ∞) ''
      {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a}) := rfl

/-- The *subset Davenport constant* $\mathsf{D}(X) \in \mathbb{N}$, defined as the supremum in `ℕ`
of positive lengths of minimal zero-sum sequences supported in `X`. -/
@[expose] noncomputable def subsetDavenportConst (X : Set G) : ℕ :=
  sSup {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a}

/-- Explicit definition of `subsetDavenportConst`. -/
theorem subsetDavenportConst_def (X : Set G) : subsetDavenportConst X =
    sSup {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a} := rfl

/-- The *extended $k$-support Davenport constant* $\mathsf{D}_\infty^{(k)}(X)$ in `ℕ∞`. -/
@[expose] noncomputable def enatSupportDavenportConst (k : ℕ) (X : Set G) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {ℓ : ℕ | 1 ≤ ℓ ∧
    ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a})

/-- Explicit definition of `enatSupportDavenportConst`. -/
theorem enatSupportDavenportConst_def (k : ℕ) (X : Set G) : enatSupportDavenportConst k X =
    sSup ((Nat.cast : ℕ → ℕ∞) '' {ℓ : ℕ | 1 ≤ ℓ ∧
      ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a}) := rfl

/-- The *$k$-support Davenport constant* $\mathsf{D}^{(k)}(X) \in \mathbb{N}$ of `X : Set G`. -/
@[expose] noncomputable def supportDavenportConst (k : ℕ) (X : Set G) : ℕ :=
  sSup {ℓ : ℕ | 1 ≤ ℓ ∧
    ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a}

/-- Explicit definition of `supportDavenportConst`. -/
theorem supportDavenportConst_def (k : ℕ) (X : Set G) : supportDavenportConst k X =
    sSup {ℓ : ℕ | 1 ≤ ℓ ∧
      ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a} := rfl

private lemma empty_subsetMinimalZeroSumLengths :
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ (∅ : Set G) ∧ IsMinimalZeroSumSeq a} = ∅ := by
  ext ℓ
  simp only [Set.mem_ofPred_eq, Set.subset_empty_iff, Set.range_eq_empty_iff, Fin.isEmpty_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hℓ ⟨h0, _⟩; omega

@[simp]
theorem subsetDavenportConst_empty : subsetDavenportConst (∅ : Set G) = 0 := by
  rw [subsetDavenportConst_def, empty_subsetMinimalZeroSumLengths]; simp

@[simp]
theorem enatSubsetDavenportConst_empty : enatSubsetDavenportConst (∅ : Set G) = 0 := by
  rw [enatSubsetDavenportConst_def, empty_subsetMinimalZeroSumLengths]; simp

private lemma addEquiv_subsetLengths_eq {H : Type*} [AddCommMonoid H] (e : G ≃+ H) (X : Set G) :
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ b : Fin ℓ → H, Set.range b ⊆ e '' X ∧ IsMinimalZeroSumSeq b} =
      {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a} := by
  ext ℓ; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun ⟨b, hbX, hb⟩ ↦ ⟨e.symm ∘ b, ?_, e.symm.isMinimalZeroSumSeq_comp_iff.mpr hb⟩,
    fun ⟨a, haX, ha⟩ ↦ ⟨e ∘ a, ?_, e.isMinimalZeroSumSeq_comp_iff.mpr ha⟩⟩
  · rintro _ ⟨i, rfl⟩; rcases hbX ⟨i, rfl⟩ with ⟨x, hx, hxe⟩; simpa [← hxe] using hx
  · rw [Set.range_comp]; exact Set.image_mono haX

private lemma addEquiv_supportLengths_eq {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    (k : ℕ) (X : Set G) :
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ b : Fin ℓ → H,
        Set.range b ⊆ e '' X ∧ (Set.range b).ncard = k ∧ IsMinimalZeroSumSeq b} =
      {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G,
        Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a} := by
  ext ℓ; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun ⟨b, hbX, hcard, hb⟩ ↦
      ⟨e.symm ∘ b, ?_, ?_, e.symm.isMinimalZeroSumSeq_comp_iff.mpr hb⟩,
    fun ⟨a, haX, hcard, ha⟩ ↦
      ⟨e ∘ a, ?_, ?_, e.isMinimalZeroSumSeq_comp_iff.mpr ha⟩⟩
  · rintro _ ⟨i, rfl⟩; rcases hbX ⟨i, rfl⟩ with ⟨x, hx, hxe⟩; simpa [← hxe] using hx
  · rw [Set.range_comp, Set.ncard_image_of_injective _ e.symm.injective, hcard]
  · rw [Set.range_comp]; exact Set.image_mono haX
  · rw [Set.range_comp, Set.ncard_image_of_injective _ e.injective, hcard]

/-- Additive equivalences preserve `enatSubsetDavenportConst` under set image. -/
theorem AddEquiv.enatSubsetDavenportConst_image {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    (X : Set G) : enatSubsetDavenportConst (e '' X) = enatSubsetDavenportConst X := by
  rw [enatSubsetDavenportConst_def, enatSubsetDavenportConst_def, addEquiv_subsetLengths_eq e X]

/-- Additive equivalences preserve `subsetDavenportConst` under set image. -/
theorem AddEquiv.subsetDavenportConst_image {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    (X : Set G) : subsetDavenportConst (e '' X) = subsetDavenportConst X := by
  rw [subsetDavenportConst_def, subsetDavenportConst_def, addEquiv_subsetLengths_eq e X]

/-- Additive equivalences preserve `enatSupportDavenportConst` under set image. -/
theorem AddEquiv.enatSupportDavenportConst_image {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    (k : ℕ) (X : Set G) :
    enatSupportDavenportConst k (e '' X) = enatSupportDavenportConst k X := by
  rw [enatSupportDavenportConst_def, enatSupportDavenportConst_def,
    addEquiv_supportLengths_eq e k X]

/-- Additive equivalences preserve `supportDavenportConst` under set image. -/
theorem AddEquiv.supportDavenportConst_image {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    (k : ℕ) (X : Set G) : supportDavenportConst k (e '' X) = supportDavenportConst k X := by
  rw [supportDavenportConst_def, supportDavenportConst_def, addEquiv_supportLengths_eq e k X]

/-- In `ℕ∞`, the $k$-support Davenport constant is at most the subset Davenport constant. -/
theorem enatSupportDavenportConst_le_enatSubsetDavenportConst (k : ℕ) (X : Set G) :
    enatSupportDavenportConst k X ≤ enatSubsetDavenportConst X := by
  rw [enatSupportDavenportConst_def, enatSubsetDavenportConst_def]
  exact sSup_le_sSup (Set.image_mono fun _ ⟨hℓ, a, haX, _, ha⟩ ↦ ⟨hℓ, a, haX, ha⟩)

/-- Monotonicity of `enatSubsetDavenportConst` with respect to subset inclusion. -/
theorem enatSubsetDavenportConst_mono {X₁ X₂ : Set G} (hsub : X₁ ⊆ X₂) :
    enatSubsetDavenportConst X₁ ≤ enatSubsetDavenportConst X₂ := by
  rw [enatSubsetDavenportConst_def, enatSubsetDavenportConst_def]
  exact sSup_le_sSup (Set.image_mono fun _ ⟨hℓ, a, haX, ha⟩ ↦ ⟨hℓ, a, haX.trans hsub, ha⟩)

/-- Monotonicity of `enatSupportDavenportConst` with respect to subset inclusion. -/
theorem enatSupportDavenportConst_mono (k : ℕ) {X₁ X₂ : Set G} (hsub : X₁ ⊆ X₂) :
    enatSupportDavenportConst k X₁ ≤ enatSupportDavenportConst k X₂ := by
  rw [enatSupportDavenportConst_def, enatSupportDavenportConst_def]
  exact sSup_le_sSup
    (Set.image_mono fun _ ⟨hℓ, a, haX, hcard, ha⟩ ↦ ⟨hℓ, a, haX.trans hsub, hcard, ha⟩)

end SubsetDavenportDefs

/-- On `Set.univ`, `enatSubsetDavenportConst` coincides with `enatDavenportConst G`. -/
theorem enatSubsetDavenportConst_univ_eq_enatDavenportConst (G : Type*) [AddCommMonoid G] :
    enatSubsetDavenportConst (Set.univ : Set G) = enatDavenportConst G := by
  simp [enatSubsetDavenportConst_def, enatDavenportConst_def]

/-- On a finite additive commutative monoid `G`, `subsetDavenportConst Set.univ` coincides with
`davenportConst G`. -/
theorem subsetDavenportConst_univ_eq_davenportConst (G : Type*) [AddCommMonoid G] [Finite G] :
    subsetDavenportConst (Set.univ : Set G) = davenportConst G := by
  simp [subsetDavenportConst_def, davenportConst_def]

section DicksonFiniteness

private lemma sum_fiber_card_smul {α M : Type*} [DecidableEq α] [AddCommMonoid M] {X : Set α}
    (F : Finset α) (hF : ∀ x, x ∈ F ↔ x ∈ X) {ℓ : ℕ} (a : Fin ℓ → α) (haX : Set.range a ⊆ X)
    (f : α → M) :
    ∑ x : ↥F, (Finset.univ.filter (fun r : Fin ℓ ↦ a r = x.val)).card • f x.val =
      ∑ r : Fin ℓ, f (a r) := by
  simp only [← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let x₀ : ↥F := ⟨a r, (hF (a r)).mpr (haX ⟨r, rfl⟩)⟩
  rw [Fintype.sum_eq_single x₀]
  · simp [x₀]
  · intro x hx
    have hne : a r ≠ x.val := fun heq ↦ hx (Subtype.ext heq.symm)
    simp [hne]

private lemma nat_sSup_le_of_forall {S : Set ℕ} {B : ℕ} (h : ∀ n ∈ S, n ≤ B) : sSup S ≤ B := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma nat_sSup_mem_of_one_le {S : Set ℕ} (hbdd : BddAbove S) (hpos : 1 ≤ sSup S) :
    sSup S ∈ S := by
  refine Nat.sSup_mem ?_ hbdd
  by_contra hemp
  simp [Set.not_nonempty_iff_eq_empty.mp hemp] at hpos

private lemma coe_nat_sSup_eq_enat_sSup {S : Set ℕ} (hbdd : BddAbove S) :
    ((sSup S : ℕ) : ℕ∞) = sSup ((Nat.cast : ℕ → ℕ∞) '' S) := by
  by_cases hne : S.Nonempty
  · refine le_antisymm (le_sSup ⟨sSup S, Nat.sSup_mem hne hbdd, rfl⟩) (sSup_le ?_)
    rintro _ ⟨ℓ, hmem, rfl⟩
    exact Nat.cast_le.mpr (le_csSup hbdd hmem)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

variable {G : Type*} [AddCommGroup G]

/-- **Dickson's lemma finiteness**: for any finite subset `X : Set G` of an additive abelian group
`G`, the set of positive lengths of minimal zero-sum sequences supported in `X` is bounded above. -/
theorem bddAbove_subsetMinimalZeroSumLengths_of_finite {X : Set G} (hX : X.Finite) :
    BddAbove {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a} := by
  classical
  let F : Finset G := hX.toFinset
  let multVec : ∀ {ℓ : ℕ}, (Fin ℓ → G) → (↥F → ℕ) :=
    fun {ℓ} a x ↦ (Finset.univ.filter (fun r : Fin ℓ ↦ a r = x.val)).card
  have hmult_len : ∀ {ℓ : ℕ} (a : Fin ℓ → G), Set.range a ⊆ X → ∑ x : ↥F, multVec a x = ℓ :=
    fun a haX ↦ by
      simpa [multVec] using sum_fiber_card_smul F (fun _ ↦ hX.mem_toFinset) a haX (fun _ ↦ (1 : ℕ))
  let S : Set (↥F → ℕ) :=
    {μ : ↥F → ℕ | ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (a : Fin ℓ → G),
      Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a ∧ μ = multVec a}
  have hanti : IsAntichain (· ≤ ·) S := by
    rintro μ₁ ⟨ℓ₁, hℓ₁, a, haX, ha, rfl⟩ μ₂ ⟨ℓ₂, _, b, hbX, hb, rfl⟩ hne hle
    apply hne
    choose C hC_sub hC_card using fun x : ↥F ↦ Finset.exists_subset_card_eq (hle x)
    have hdisj : (↑(Finset.univ : Finset ↥F) : Set ↥F).PairwiseDisjoint C := by
      intro x₁ _ x₂ _ hxne
      refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hxne (Subtype.ext ?_)
      exact ((Finset.mem_filter.mp (hC_sub x₁ hr₁)).2).symm.trans
        (Finset.mem_filter.mp (hC_sub x₂ hr₂)).2
    let I : Finset (Fin ℓ₂) := Finset.univ.biUnion C
    have hIcard : I.card = ℓ₁ := by
      rw [Finset.card_biUnion hdisj]; simp_rw [hC_card]; exact hmult_len a haX
    have hIsum : ∑ r ∈ I, b r = 0 := by
      rw [Finset.sum_biUnion hdisj]
      have hC_sum : ∀ x : ↥F, ∑ r ∈ C x, b r = multVec a x • x.val := fun x ↦ by
        rw [Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp (hC_sub x hr)).2,
          Finset.sum_const, hC_card x]
      simp_rw [hC_sum]
      have htot := sum_fiber_card_smul F (fun _ ↦ hX.mem_toFinset) a haX id
      exact htot.trans (isZeroSumSeq_iff.mp ha.isZeroSumSeq)
    have huniv : I = Finset.univ :=
      (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hb).2 I
        (Finset.card_pos.mp (hIcard ▸ hℓ₁)) hIsum
    have hsum_eq : ∑ x : ↥F, multVec a x = ∑ x : ↥F, multVec b x := by
      rw [hmult_len a haX, hmult_len b hbX, ← hIcard, huniv, Finset.card_univ, Fintype.card_fin]
    funext x
    exact (Finset.sum_eq_sum_iff_of_le fun y _ ↦ hle y).mp hsum_eq x (Finset.mem_univ x)
  have hS_fin : S.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  refine BddAbove.mono ?_ ((hS_fin.image fun μ : ↥F → ℕ ↦ ∑ x : ↥F, μ x).bddAbove)
  rintro ℓ ⟨hℓ, a, haX, ha⟩
  exact ⟨multVec a, ⟨ℓ, hℓ, a, haX, ha, rfl⟩, hmult_len a haX⟩

/-- For any finite subset `X : Set G` and `k : ℕ`, the set of positive lengths of minimal zero-sum
sequences supported in `X` with support cardinality `k` is bounded above. -/
theorem bddAbove_supportMinimalZeroSumLengths_of_finite (k : ℕ) {X : Set G} (hX : X.Finite) :
    BddAbove {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G,
      Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a} := by
  refine BddAbove.mono ?_ (bddAbove_subsetMinimalZeroSumLengths_of_finite hX)
  rintro ℓ ⟨hℓ, a, haX, _, ha⟩; exact ⟨hℓ, a, haX, ha⟩

/-- Every minimal zero-sum sequence of positive length `ℓ ≥ 1` supported in a finite subset `X`
satisfies `ℓ ≤ subsetDavenportConst X`. -/
theorem IsMinimalZeroSumSeq.le_subsetDavenportConst {X : Set G} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → G} (haX : Set.range a ⊆ X) (hX : X.Finite) (ha : IsMinimalZeroSumSeq a) :
    ℓ ≤ subsetDavenportConst X :=
  le_csSup (bddAbove_subsetMinimalZeroSumLengths_of_finite hX) ⟨hℓ, a, haX, ha⟩

/-- Every minimal zero-sum sequence of positive length `ℓ ≥ 1` supported in a finite subset `X`
with support cardinality `k` satisfies `ℓ ≤ supportDavenportConst k X`. -/
theorem IsMinimalZeroSumSeq.le_supportDavenportConst {X : Set G} {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → G} (haX : Set.range a ⊆ X) (hcard : (Set.range a).ncard = k) (hX : X.Finite)
    (ha : IsMinimalZeroSumSeq a) :
    ℓ ≤ supportDavenportConst k X :=
  le_csSup (bddAbove_supportMinimalZeroSumLengths_of_finite k hX) ⟨hℓ, a, haX, hcard, ha⟩

/-- For any finite subset `X : Set G` and `k : ℕ`,
`supportDavenportConst k X ≤ subsetDavenportConst X`. -/
theorem supportDavenportConst_le_subsetDavenportConst (k : ℕ) {X : Set G} (hX : X.Finite) :
    supportDavenportConst k X ≤ subsetDavenportConst X :=
  nat_sSup_le_of_forall fun _ ⟨hℓ, _, haX, _, ha⟩ ↦
    IsMinimalZeroSumSeq.le_subsetDavenportConst hℓ haX hX ha

/-- Subset monotonicity of `subsetDavenportConst`: if `X₁ ⊆ X₂` and `X₂` is finite, then
`subsetDavenportConst X₁ ≤ subsetDavenportConst X₂`. -/
theorem subsetDavenportConst_mono {X₁ X₂ : Set G} (hsub : X₁ ⊆ X₂) (hX₂ : X₂.Finite) :
    subsetDavenportConst X₁ ≤ subsetDavenportConst X₂ :=
  nat_sSup_le_of_forall fun _ ⟨hℓ, _, haX₁, ha⟩ ↦
    IsMinimalZeroSumSeq.le_subsetDavenportConst hℓ (haX₁.trans hsub) hX₂ ha

/-- Subset monotonicity of `supportDavenportConst`: if `X₁ ⊆ X₂` and `X₂` is finite, then
`supportDavenportConst k X₁ ≤ supportDavenportConst k X₂`. -/
theorem supportDavenportConst_mono (k : ℕ) {X₁ X₂ : Set G} (hsub : X₁ ⊆ X₂) (hX₂ : X₂.Finite) :
    supportDavenportConst k X₁ ≤ supportDavenportConst k X₂ :=
  nat_sSup_le_of_forall fun _ ⟨hℓ, _, haX₁, hcard, ha⟩ ↦
    IsMinimalZeroSumSeq.le_supportDavenportConst hℓ (haX₁.trans hsub) hcard hX₂ ha

/-- If `X : Set G` is finite and `0 ∈ X`, then `1 ≤ subsetDavenportConst X`. -/
theorem one_le_subsetDavenportConst_of_zero_mem {X : Set G} (hX : X.Finite) (h0 : 0 ∈ X) :
    1 ≤ subsetDavenportConst X :=
  IsMinimalZeroSumSeq.le_subsetDavenportConst le_rfl (by rintro _ ⟨_, rfl⟩; exact h0) hX
    (isMinimalZeroSumSeq_zero_fin_one G)

/-- Extremal attainment for `subsetDavenportConst` when `X` is finite and
`1 ≤ subsetDavenportConst X`. -/
theorem exists_isMinimalZeroSumSeq_subsetDavenportConst_of_pos {X : Set G} (hX : X.Finite)
    (hpos : 1 ≤ subsetDavenportConst X) :
    ∃ a : Fin (subsetDavenportConst X) → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a :=
  (nat_sSup_mem_of_one_le (bddAbove_subsetMinimalZeroSumLengths_of_finite hX) hpos).2

/-- Extremal attainment for `subsetDavenportConst` when `X` is finite and `0 ∈ X`. -/
theorem exists_isMinimalZeroSumSeq_subsetDavenportConst {X : Set G} (hX : X.Finite)
    (h0 : 0 ∈ X) :
    1 ≤ subsetDavenportConst X ∧
      ∃ a : Fin (subsetDavenportConst X) → G, Set.range a ⊆ X ∧ IsMinimalZeroSumSeq a :=
  let hpos := one_le_subsetDavenportConst_of_zero_mem hX h0
  ⟨hpos, exists_isMinimalZeroSumSeq_subsetDavenportConst_of_pos hX hpos⟩

/-- Extremal attainment for `supportDavenportConst` when `X` is finite and
`1 ≤ supportDavenportConst k X`. -/
theorem exists_isMinimalZeroSumSeq_supportDavenportConst {X : Set G} {k : ℕ} (hX : X.Finite)
    (hpos : 1 ≤ supportDavenportConst k X) :
    ∃ a : Fin (supportDavenportConst k X) → G,
      Set.range a ⊆ X ∧ (Set.range a).ncard = k ∧ IsMinimalZeroSumSeq a :=
  (nat_sSup_mem_of_one_le (bddAbove_supportMinimalZeroSumLengths_of_finite k hX) hpos).2

/-- For every finite subset `X : Set G` of an additive abelian group `G`,
`(subsetDavenportConst X : ℕ∞) = enatSubsetDavenportConst X`. -/
theorem coe_subsetDavenportConst_eq_enatSubsetDavenportConst {X : Set G} (hX : X.Finite) :
    (subsetDavenportConst X : ℕ∞) = enatSubsetDavenportConst X :=
  coe_nat_sSup_eq_enat_sSup (bddAbove_subsetMinimalZeroSumLengths_of_finite hX)

/-- For every finite subset `X : Set G` of an additive abelian group `G` and `k : ℕ`,
`(supportDavenportConst k X : ℕ∞) = enatSupportDavenportConst k X`. -/
theorem coe_supportDavenportConst_eq_enatSupportDavenportConst {X : Set G} {k : ℕ}
    (hX : X.Finite) :
    (supportDavenportConst k X : ℕ∞) = enatSupportDavenportConst k X :=
  coe_nat_sSup_eq_enat_sSup (bddAbove_supportMinimalZeroSumLengths_of_finite k hX)

end DicksonFiniteness

section ConcreteIntBenchmarks

/-- The subset Davenport constant of `{-1, 0, 1}` in `ℤ` is `2`. -/
theorem subsetDavenportConst_neg_one_zero_one_int :
    subsetDavenportConst ({-1, 0, 1} : Set ℤ) = 2 := by
  have hfin : ({-1, 0, 1} : Set ℤ).Finite := by simp
  have hge : 2 ≤ subsetDavenportConst ({-1, 0, 1} : Set ℤ) :=
    IsMinimalZeroSumSeq.le_subsetDavenportConst (by decide)
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp) hfin
      (isMinimalZeroSumSeq_pair_neg Int.one_ne_zero)
  have hle : subsetDavenportConst ({-1, 0, 1} : Set ℤ) ≤ 2 := by
    refine nat_sSup_le_of_forall fun ℓ ⟨_, a, haX, ha⟩ ↦ ?_
    by_contra! hgt
    have hne0 : ∀ i : Fin ℓ, a i ≠ 0 := ha.ne_zero (by omega)
    have hpm : ∀ i : Fin ℓ, a i = -1 ∨ a i = 1 := fun i ↦ by
      rcases haX ⟨i, rfl⟩ with h | h | h
      · exact Or.inl h
      · exact (hne0 i h).elim
      · exact Or.inr h
    have hex_pos : ∃ i : Fin ℓ, a i = 1 := by
      by_contra! hall_neg
      have hall : ∀ i : Fin ℓ, a i = -1 := fun i ↦ (hpm i).resolve_right (hall_neg i)
      have hsum := isZeroSumSeq_iff.mp ha.isZeroSumSeq
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      omega
    have hex_neg : ∃ i : Fin ℓ, a i = -1 := by
      by_contra! hall_pos
      have hall : ∀ i : Fin ℓ, a i = 1 := fun i ↦ (hpm i).resolve_left (hall_pos i)
      have hsum := isZeroSumSeq_iff.mp ha.isZeroSumSeq
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hsum
      omega
    rcases hex_pos with ⟨i₁, hi₁⟩; rcases hex_neg with ⟨i₂, hi₂⟩
    have hne12 : i₁ ≠ i₂ := fun heq ↦ by subst heq; omega
    let I : Finset (Fin ℓ) := {i₁, i₂}
    have hIsum : ∑ i ∈ I, a i = 0 := by rw [Finset.sum_pair hne12, hi₁, hi₂]; omega
    have huniv : I = Finset.univ :=
      (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp ha).2 I ⟨i₁, by simp [I]⟩ hIsum
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_pair hne12, Finset.card_univ, Fintype.card_fin] at hcard; omega
  omega

/-- The $2$-support Davenport constant of `{-1, 0, 1}` in `ℤ` is `2`. -/
theorem supportDavenportConst_two_neg_one_zero_one_int :
    supportDavenportConst 2 ({-1, 0, 1} : Set ℤ) = 2 := by
  have hfin : ({-1, 0, 1} : Set ℤ).Finite := by simp
  have hle : supportDavenportConst 2 ({-1, 0, 1} : Set ℤ) ≤ 2 :=
    (supportDavenportConst_le_subsetDavenportConst 2 hfin).trans
      subsetDavenportConst_neg_one_zero_one_int.le
  have hinj : Function.Injective ![(1 : ℤ), -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hcard : (Set.range ![(1 : ℤ), -1]).ncard = 2 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hge : 2 ≤ supportDavenportConst 2 ({-1, 0, 1} : Set ℤ) :=
    IsMinimalZeroSumSeq.le_supportDavenportConst (by decide)
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp) hcard hfin
      (isMinimalZeroSumSeq_pair_neg Int.one_ne_zero)
  omega

/-- The extended subset Davenport constant of `Set.univ : Set ℤ` is `⊤`. -/
theorem enatSubsetDavenportConst_univ_int :
    enatSubsetDavenportConst (Set.univ : Set ℤ) = ⊤ := by
  rw [enatSubsetDavenportConst_univ_eq_enatDavenportConst, enatDavenportConst_int_eq_top]

end ConcreteIntBenchmarks

end PaperLib
