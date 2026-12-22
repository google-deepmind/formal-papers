module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.GroupTheory.Braid.ArtinFaithfulness
public import PaperLib.GroupTheory.Braid.FramedBraid
public import PaperLib.GroupTheory.LimitGroup.Magnus
public import Mathlib.Data.List.Shortlex

/-!
# Bi-Orderability of Finite Pure Braid Groups and the Magnus Shortlex Cone

This module constructs lexicographic bi-positive cones on semidirect products under
cone-preserving group actions, proves that basis-conjugating endomorphisms of finite-rank free
groups preserve the Magnus shortlex bi-positive cone on `FreeGroup (Fin n)`, and combines Emil
Artin's pure braid combing isomorphism with this invariance to construct an explicit
inclusion-compatible tower of bi-positive cones on all finite pure braid groups
`TauCeti.BraidGroup.pureSubgroup n` (establishing the Kim–Rolfsen bi-orderability theorem under
standard Lean axioms). It also establishes the Garside conjugation-swap obstruction showing that
`TauCeti.BraidGroup n` is bi-orderable if and only if `n ≤ 2`.

## Main declarations

- `Group.semidirectBiPositiveCone`, `Group.IsBiPositiveCone.semidirectProduct`,
  `Group.IsBiOrderable.semidirectProduct_of_invariant_cone`: lexicographic bi-positive cones and
  bi-orderability of semidirect products `N ⋊[φ] G` under `φ`-invariant bi-positive cones on `N`.
- `FreeGroup.magnusShortlexCone`, `FreeGroup.map_mem_magnusShortlexCone_of_conj_of`,
  `FreeGroup.isBiPositiveCone_magnusShortlexCone`: the shortlex Magnus bi-positive cone on
  `FreeGroup (Fin n)` and its invariance under basis-conjugating endomorphisms.
- `TauCeti.BraidGroup.exists_conj_pureArtinRep_of`,
  `TauCeti.BraidGroup.pureArtinRep_mem_magnusShortlexCone`,
  `TauCeti.BraidGroup.prefixIncl_injective`, `TauCeti.BraidGroup.exponentSum_prefixIncl`,
  `TauCeti.BraidGroup.pureCastSuccHom`, `TauCeti.BraidGroup.purePrefixIncl`,
  `TauCeti.BraidGroup.pureBiPositiveCone`,
  `TauCeti.BraidGroup.isBiPositiveCone_pureBiPositiveCone`,
  `TauCeti.BraidGroup.isBiOrderable_pureSubgroup`,
  `TauCeti.BraidGroup.not_isBiOrderable_braidGroup_of_three_le`,
  `TauCeti.BraidGroup.isBiOrderable_braidGroup_iff`: invariance of the Magnus cone under
  `pureArtinRep n`, injectivity of prefix strand inclusions, coherent combing bi-positive cones
  and bi-orderability of `pureSubgroup n` for every `n : ℕ`, and the sharp $n \le 2$
  bi-orderability characterization for `BraidGroup n`.

## References

* R. M. de A. Cruz, *Intermediate subgroups of braid groups are not bi-orderable*,
  arXiv:2510.24947 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Lexicographic Bi-Positive Cones on Semidirect Products -/

namespace Group

section SemidirectBiPositiveCone

variable {N G : Type*} [Group N] [Group G]

/-- Lexicographic positive cone on a semidirect product `N ⋊[φ] G` prioritizing the quotient
factor `G` over the normal fiber `N`: an element `s` lies in `semidirectBiPositiveCone φ PN PG`
when either `s.right ∈ PG` or `s.right = 1` and `s.left ∈ PN`. -/
def semidirectBiPositiveCone (φ : G →* MulAut N) (PN : Set N) (PG : Set G) : Set (N ⋊[φ] G) :=
  {s : N ⋊[φ] G | s.right ∈ PG ∨ (s.right = 1 ∧ s.left ∈ PN)}

/-- Definitional formula for `Group.semidirectBiPositiveCone`. -/
theorem semidirectBiPositiveCone_def (φ : G →* MulAut N) (PN : Set N) (PG : Set G) :
    semidirectBiPositiveCone φ PN PG =
      {s : N ⋊[φ] G | s.right ∈ PG ∨ (s.right = 1 ∧ s.left ∈ PN)} :=
  (rfl)

/-- Membership in `Group.semidirectBiPositiveCone φ PN PG`. -/
@[simp, grind =] theorem mem_semidirectBiPositiveCone_iff {φ : G →* MulAut N} {PN : Set N}
    {PG : Set G} {s : N ⋊[φ] G} :
    s ∈ semidirectBiPositiveCone φ PN PG ↔ s.right ∈ PG ∨ (s.right = 1 ∧ s.left ∈ PN) := Iff.rfl

/-- An element of the normal factor `SemidirectProduct.inl x` lies in `semidirectBiPositiveCone`
iff `x ∈ PN` (provided `1 ∉ PG`). -/
@[grind =] theorem inl_mem_semidirectBiPositiveCone_iff {φ : G →* MulAut N} {PN : Set N}
    {PG : Set G} (hPG : (1 : G) ∉ PG) {x : N} :
    SemidirectProduct.inl x ∈ semidirectBiPositiveCone φ PN PG ↔ x ∈ PN := by simp [hPG]

/-- An element of the quotient section `SemidirectProduct.inr g` lies in
`semidirectBiPositiveCone` iff `g ∈ PG` (provided `1 ∉ PN`). -/
@[grind =] theorem inr_mem_semidirectBiPositiveCone_iff {φ : G →* MulAut N} {PN : Set N}
    {PG : Set G} (hPN : (1 : N) ∉ PN) {g : G} :
    SemidirectProduct.inr g ∈ semidirectBiPositiveCone φ PN PG ↔ g ∈ PG := by simp [hPN]

private lemma semidirect_conj_inl (φ : G →* MulAut N) (t : N ⋊[φ] G) (x : N) :
    t * SemidirectProduct.inl x * t⁻¹ =
      SemidirectProduct.inl (t.left * φ t.right x * t.left⁻¹) := by
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, mul_one,
      SemidirectProduct.inv_left, map_inv, MulAut.inv_def]
    have hcancel : φ t.right ((φ t.right).symm t.left) = t.left :=
      MulEquiv.apply_symm_apply _ _
    rw [hcancel, mul_assoc]
  · simp

/-- If `PN` is a `φ`-invariant bi-positive cone on `N` and `PG` is a bi-positive cone on `G`, then
`Group.semidirectBiPositiveCone φ PN PG` is a bi-positive cone on `N ⋊[φ] G`. -/
theorem IsBiPositiveCone.semidirectProduct {φ : G →* MulAut N} {PN : Set N} {PG : Set G}
    (hPN : IsBiPositiveCone PN) (hPG : IsBiPositiveCone PG)
    (hφ : ∀ g : G, ∀ x ∈ PN, φ g x ∈ PN) :
    IsBiPositiveCone (semidirectBiPositiveCone φ PN PG) := by
  refine ⟨⟨fun {a b} ha hb ↦ ?_, ?_, fun s ↦ ?_⟩, fun t {s} hs ↦ ?_⟩
  · rcases ha with haG | ⟨ha1, haN⟩ <;> rcases hb with hbG | ⟨hb1, hbN⟩
    · exact Or.inl (SemidirectProduct.mul_right a b ▸ hPG.isLeftPositiveCone.mul_mem haG hbG)
    · exact Or.inl (by rw [SemidirectProduct.mul_right, hb1, mul_one]; exact haG)
    · exact Or.inl (by rw [SemidirectProduct.mul_right, ha1, one_mul]; exact hbG)
    · refine Or.inr ⟨by rw [SemidirectProduct.mul_right, ha1, hb1, mul_one], ?_⟩
      rw [SemidirectProduct.mul_left, ha1, map_one, MulAut.one_apply]
      exact hPN.isLeftPositiveCone.mul_mem haN hbN
  · rintro (h1G | ⟨_, h1N⟩)
    · exact hPG.isLeftPositiveCone.one_notMem h1G
    · exact hPN.isLeftPositiveCone.one_notMem h1N
  · rcases hPG.isLeftPositiveCone.trichotomy s.right with hsR1 | hsRP | hsRinv
    · have hs_inl : s = SemidirectProduct.inl s.left :=
        SemidirectProduct.ext rfl hsR1
      rcases hPN.isLeftPositiveCone.trichotomy s.left with hsL1 | hsLP | hsLinv
      · exact Or.inl (SemidirectProduct.ext hsL1 hsR1)
      · exact Or.inr (Or.inl (Or.inr ⟨hsR1, hsLP⟩))
      · refine Or.inr (Or.inr ?_)
        rw [hs_inl, ← map_inv SemidirectProduct.inl]
        exact Or.inr ⟨rfl, hsLinv⟩
    · exact Or.inr (Or.inl (Or.inl hsRP))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hsRinv)))
  · rcases hs with hsG | ⟨hs1, hsN⟩
    · refine Or.inl ?_
      have hr : (t * s * t⁻¹).right = t.right * s.right * t.right⁻¹ := by simp
      rw [hr]
      exact hPG.conj_mem t.right hsG
    · have hs_inl : s = SemidirectProduct.inl s.left := SemidirectProduct.ext rfl hs1
      rw [hs_inl, semidirect_conj_inl]
      exact Or.inr ⟨rfl, hPN.conj_mem t.left (hφ t.right s.left hsN)⟩

/-- If `N` admits a `φ`-invariant bi-positive cone and `G` is bi-orderable, then `N ⋊[φ] G` is
bi-orderable. -/
theorem IsBiOrderable.semidirectProduct_of_invariant_cone {φ : G →* MulAut N} {PN : Set N}
    (hPN : IsBiPositiveCone PN) (hG : IsBiOrderable G)
    (hφ : ∀ g : G, ∀ x ∈ PN, φ g x ∈ PN) :
    IsBiOrderable (N ⋊[φ] G) := by
  obtain ⟨PG, hPG⟩ := isBiOrderable_iff_exists_biPositiveCone.mp hG
  exact isBiOrderable_iff_exists_biPositiveCone.mpr ⟨_, hPN.semidirectProduct hPG hφ⟩

end SemidirectBiPositiveCone

end Group

/-! ### 2. Basis-Conjugating Automorphisms and the Magnus Shortlex Cone on `FreeGroup (Fin n)` -/

namespace FreeGroup

section FreeMagnusCone

open TauCeti TauCeti.WordSeries

private local instance instDecidableEqFreeMonoidFin {n : ℕ} :
    DecidableEq (FreeMonoid (Fin n)) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm

private def wordsEq (n : ℕ) : ℕ → Finset (FreeMonoid (Fin n))
  | 0 => {1}
  | m + 1 =>
    (Finset.univ ×ˢ wordsEq n m).image (fun p : Fin n × FreeMonoid (Fin n) ↦
      FreeMonoid.of p.1 * p.2)

private lemma mem_wordsEq_iff {n m : ℕ} {v : FreeMonoid (Fin n)} :
    v ∈ wordsEq n m ↔ v.toList.length = m := by
  induction m generalizing v with
  | zero =>
    simp only [wordsEq, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ by rw [h, FreeMonoid.toList_one], fun h ↦ FreeMonoid.ext h⟩
  | succ m ih =>
    simp only [wordsEq, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Prod.exists, ih]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨a, u, hu, rfl⟩
      simp [hu]
    · obtain ⟨a, l, hl⟩ := List.exists_of_length_succ v.toList hv
      refine ⟨a, FreeMonoid.ofList l, ?_, ?_⟩
      · have hlen := congrArg List.length hl
        simp only [List.length_cons] at hlen
        rw [FreeMonoid.toList_ofList]
        omega
      · rw [← FreeMonoid.ofList_cons, ← hl, FreeMonoid.ofList_toList]

private def wordsLe (n N : ℕ) : Finset (FreeMonoid (Fin n)) :=
  (Finset.range (N + 1)).biUnion (wordsEq n)

private lemma mem_wordsLe_iff {n N : ℕ} {v : FreeMonoid (Fin n)} :
    v ∈ wordsLe n N ↔ v.toList.length ≤ N := by
  simp only [wordsLe, Finset.mem_biUnion, Finset.mem_range, mem_wordsEq_iff]
  exact ⟨fun ⟨a, ha, hlen⟩ ↦ by omega, fun hle ↦ ⟨v.toList.length, by omega, rfl⟩⟩

private lemma coeff_lift_eq_zero_of_length_lt {n : ℕ} {δ : Fin n → WordSeries (Fin n) ℤ}
    (hδ0 : ∀ k, coeff 1 (δ k) = 0) {v w : FreeMonoid (Fin n)}
    (hlen : w.toList.length < v.toList.length) :
    coeff w (FreeMonoid.lift δ v) = 0 := by
  rw [← FreeMonoid.ofList_toList v]
  generalize v.toList = l at hlen
  induction l generalizing w with
  | nil => simp at hlen
  | cons a l ih =>
    rw [FreeMonoid.ofList_cons, _root_.map_mul, FreeMonoid.lift_eval_of]
    rw [← FreeMonoid.ofList_toList w]
    rcases hw : w.toList with _ | ⟨b, lw⟩
    · rw [FreeMonoid.ofList_nil, ← constantCoeff_apply, _root_.map_mul, constantCoeff_apply,
        hδ0 a, zero_mul]
    · rw [FreeMonoid.ofList_cons, ← coeff_leftDeriv, leftDeriv_mul, constantCoeff_apply, hδ0 a,
        map_zero, zero_mul, zero_add, coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hplen := congrArg (fun u : FreeMonoid (Fin n) ↦ u.toList.length)
        (Finset.mem_mulAntidiagonal.mp hp)
      simp only [FreeMonoid.toList_mul, List.length_append] at hplen
      rw [FreeMonoid.toList_ofList] at hplen
      simp only [hw, List.length_cons] at hlen
      rw [ih (by omega), mul_zero]

private lemma coeff_lift_of_length_eq {n : ℕ} {δ : Fin n → WordSeries (Fin n) ℤ}
    (hδ0 : ∀ k, coeff 1 (δ k) = 0)
    (hδ1 : ∀ i j : Fin n, coeff (FreeMonoid.of j) (δ i) = if j = i then 1 else 0)
    {v w : FreeMonoid (Fin n)} (hlen : w.toList.length = v.toList.length) :
    coeff w (FreeMonoid.lift δ v) = if w = v then 1 else 0 := by
  rw [← FreeMonoid.ofList_toList v]
  generalize v.toList = l at hlen
  induction l generalizing w with
  | nil =>
    have hw : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by simpa using hlen))
    subst hw
    simp
  | cons a l ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨b, lw, hlw⟩ := List.exists_of_length_succ w.toList hlen
    have hw_eq : w = FreeMonoid.of b * FreeMonoid.ofList lw := by
      rw [← FreeMonoid.ofList_cons, ← hlw, FreeMonoid.ofList_toList]
    have hlen' : (FreeMonoid.ofList lw).toList.length = l.length := by
      have h1 := congrArg List.length hlw
      simp only [List.length_cons] at h1
      rw [FreeMonoid.toList_ofList]
      omega
    rw [hw_eq, FreeMonoid.ofList_cons, _root_.map_mul, FreeMonoid.lift_eval_of, ← coeff_leftDeriv,
      leftDeriv_mul, constantCoeff_apply, hδ0 a, map_zero, zero_mul, zero_add, coeff_mul,
      Finset.sum_eq_single (1, FreeMonoid.ofList lw)]
    · rw [coeff_leftDeriv, mul_one, hδ1 a b, ih hlen']
      have heq_iff :
          FreeMonoid.of b * FreeMonoid.ofList lw = FreeMonoid.of a * FreeMonoid.ofList l ↔
            b = a ∧ FreeMonoid.ofList lw = FreeMonoid.ofList l := by
        simp [← FreeMonoid.ofList_cons, FreeMonoid.ext_iff]
      simp only [heq_iff]
      split_ifs <;> simp_all
    · intro p hp hne
      have hpm := Finset.mem_mulAntidiagonal.mp hp
      have hp1_ne : p.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by simpa [h1] using hpm))
      have hp1_pos : 0 < p.1.toList.length :=
        List.length_pos_iff.mpr fun hnil ↦ hp1_ne (FreeMonoid.ext hnil)
      have hplen := congrArg (fun u : FreeMonoid (Fin n) ↦ u.toList.length) hpm
      simp only [FreeMonoid.toList_mul, List.length_append] at hplen
      have hplen' : p.1.toList.length + p.2.toList.length = lw.length := hplen
      have hlwl : lw.length = l.length := hlen'
      have hlt' : p.2.toList.length < (FreeMonoid.ofList l).toList.length := by
        change p.2.toList.length < l.length; omega
      rw [coeff_lift_eq_zero_of_length_lt hδ0 hlt', mul_zero]
    · simp

private lemma sum_wordsLe_coeff_lift_eq {n : ℕ} {δ : Fin n → WordSeries (Fin n) ℤ}
    (hδ0 : ∀ k, coeff 1 (δ k) = 0) (f : WordSeries (Fin n) ℤ) {w : FreeMonoid (Fin n)} {N : ℕ}
    (hN : w.toList.length ≤ N) :
    ∑ v ∈ wordsLe n N, coeff v f * coeff w (FreeMonoid.lift δ v) =
      ∑ v ∈ wordsLe n w.toList.length, coeff v f * coeff w (FreeMonoid.lift δ v) := by
  symm
  refine Finset.sum_subset (fun v hv ↦ ?_) (fun v _ hvnot ↦ ?_)
  · rw [mem_wordsLe_iff] at hv ⊢
    omega
  · rw [mem_wordsLe_iff, not_le] at hvnot
    rw [coeff_lift_eq_zero_of_length_lt hδ0 hvnot, mul_zero]

private noncomputable def substWordSeries {n : ℕ} (δ : Fin n → WordSeries (Fin n) ℤ)
    (hδ0 : ∀ k, coeff 1 (δ k) = 0) :
    WordSeries (Fin n) ℤ →+* WordSeries (Fin n) ℤ where
  toFun f := WordSeries.mk fun w ↦
    ∑ v ∈ wordsLe n w.toList.length, coeff v f * coeff w (FreeMonoid.lift δ v)
  map_one' := by
    ext w
    simp only [coeff_mk]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro v _ hv1
      simp [hv1]
    · intro h1
      exact (h1 (mem_wordsLe_iff.mpr (Nat.zero_le _))).elim
  map_zero' := by ext w; simp
  map_add' f g := by ext w; simp [add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    ext w
    simp only [coeff_mk, coeff_mul]
    set L := w.toList.length
    have hrhs :
        ∑ q ∈ Finset.mulAntidiagonal w,
          (∑ u₁ ∈ wordsLe n q.1.toList.length, coeff u₁ f * coeff q.1 (FreeMonoid.lift δ u₁)) *
          (∑ u₂ ∈ wordsLe n q.2.toList.length, coeff u₂ g * coeff q.2 (FreeMonoid.lift δ u₂)) =
        ∑ p ∈ wordsLe n L ×ˢ wordsLe n L,
          coeff p.1 f * coeff p.2 g * coeff w (FreeMonoid.lift δ (p.1 * p.2)) := by
      have hstep : ∀ q ∈ Finset.mulAntidiagonal w,
          (∑ u₁ ∈ wordsLe n q.1.toList.length, coeff u₁ f * coeff q.1 (FreeMonoid.lift δ u₁)) *
          (∑ u₂ ∈ wordsLe n q.2.toList.length, coeff u₂ g * coeff q.2 (FreeMonoid.lift δ u₂)) =
          ∑ p ∈ wordsLe n L ×ˢ wordsLe n L,
            (coeff p.1 f * coeff p.2 g) *
              (coeff q.1 (FreeMonoid.lift δ p.1) * coeff q.2 (FreeMonoid.lift δ p.2)) := by
        intro q hq
        have hqlen := congrArg (fun u : FreeMonoid (Fin n) ↦ u.toList.length)
          (Finset.mem_mulAntidiagonal.mp hq)
        simp only [FreeMonoid.toList_mul, List.length_append] at hqlen
        rw [← sum_wordsLe_coeff_lift_eq hδ0 f (N := L) (by omega),
          ← sum_wordsLe_coeff_lift_eq hδ0 g (N := L) (by omega), Finset.sum_mul_sum,
          ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.mul_sum, _root_.map_mul (FreeMonoid.lift δ), ← coeff_mul]
    rw [hrhs]
    set S := (wordsLe n L).biUnion Finset.mulAntidiagonal
    have hlhs :
        ∑ v ∈ wordsLe n L,
          (∑ p ∈ Finset.mulAntidiagonal v, coeff p.1 f * coeff p.2 g) *
            coeff w (FreeMonoid.lift δ v) =
        ∑ p ∈ S, coeff p.1 f * coeff p.2 g * coeff w (FreeMonoid.lift δ (p.1 * p.2)) := by
      have hdisj : Set.PairwiseDisjoint (wordsLe n L : Set (FreeMonoid (Fin n)))
          Finset.mulAntidiagonal :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
          hne ((Finset.mem_mulAntidiagonal.mp hp₁).symm.trans
            (Finset.mem_mulAntidiagonal.mp hp₂))
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_mulAntidiagonal.mp hp]
    rw [hlhs]
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hpnot ↦ ?_)
    · simp only [S, Finset.mem_biUnion, mem_wordsLe_iff, Finset.mem_mulAntidiagonal] at hp
      rcases hp with ⟨v, hvL, hpv⟩
      have hplen := congrArg (fun u : FreeMonoid (Fin n) ↦ u.toList.length) hpv
      simp only [FreeMonoid.toList_mul, List.length_append] at hplen
      simp only [Finset.mem_product, mem_wordsLe_iff]
      omega
    · have hnotL : p.1 * p.2 ∉ wordsLe n L := fun hmem ↦
        hpnot (Finset.mem_biUnion.mpr ⟨p.1 * p.2, hmem, Finset.mem_mulAntidiagonal.mpr rfl⟩)
      rw [mem_wordsLe_iff, not_le] at hnotL
      rw [coeff_lift_eq_zero_of_length_lt hδ0 hnotL, mul_zero]

private lemma constantCoeff_substWordSeries {n : ℕ} (δ : Fin n → WordSeries (Fin n) ℤ)
    (hδ0 : ∀ k, coeff 1 (δ k) = 0) (f : WordSeries (Fin n) ℤ) :
    constantCoeff (substWordSeries δ hδ0 f) = constantCoeff f := by
  have hw0 : wordsLe n 0 = {1} := by
    ext v
    simp [mem_wordsLe_iff, List.length_eq_zero_iff, FreeMonoid.ext_iff]
  simp [constantCoeff_apply, substWordSeries, hw0]

private lemma substWordSeries_X {n : ℕ} (δ : Fin n → WordSeries (Fin n) ℤ)
    (hδ0 : ∀ k, coeff 1 (δ k) = 0) (k : Fin n) :
    substWordSeries δ hδ0 (X k) = δ k := by
  ext w
  simp only [substWordSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mk]
  rw [← sum_wordsLe_coeff_lift_eq hδ0 (X k) (le_max_left w.toList.length 1),
    Finset.sum_eq_single (FreeMonoid.of k)]
  · simp
  · intro v _ hvk; simp [hvk]
  · intro hnot; exact (hnot (mem_wordsLe_iff.mpr (by simp))).elim

private lemma coeff_substWordSeries_eq_of_length_le {n m : ℕ} {δ : Fin n → WordSeries (Fin n) ℤ}
    (hδ0 : ∀ k, coeff 1 (δ k) = 0)
    (hδ1 : ∀ i j : Fin n, coeff (FreeMonoid.of j) (δ i) = if j = i then 1 else 0)
    {f : WordSeries (Fin n) ℤ}
    (hf : ∀ v : FreeMonoid (Fin n), v.toList.length < m → coeff v f = 0)
    {w : FreeMonoid (Fin n)} (hw : w.toList.length ≤ m) :
    coeff w (substWordSeries δ hδ0 f) = coeff w f := by
  simp only [substWordSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mk]
  rw [Finset.sum_eq_single w]
  · rw [coeff_lift_of_length_eq hδ0 hδ1 rfl, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
  · intro v hv hvw
    have hvlen := mem_wordsLe_iff.mp hv
    by_cases hlt : v.toList.length < w.toList.length
    · rw [hf v (by omega), zero_mul]
    · have heq : w.toList.length = v.toList.length := by omega
      rw [coeff_lift_of_length_eq hδ0 hδ1 heq, ite_eq_right_iff.mpr (fun h ↦ (hvw h.symm).elim),
        mul_zero]
  · intro hnot; exact (hnot (mem_wordsLe_iff.mpr le_rfl)).elim

private noncomputable abbrev magnusSeries {n : ℕ} (x : FreeGroup (Fin n)) :
    WordSeries (Fin n) ℤ :=
  (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) : (WordSeries (Fin n) ℤ)ˣ) :
    WordSeries (Fin n) ℤ)

private lemma magnusSeries_one (n : ℕ) : magnusSeries (1 : FreeGroup (Fin n)) = 1 := by
  simp [magnusSeries]

private lemma magnusSeries_mul {n : ℕ} (x y : FreeGroup (Fin n)) :
    magnusSeries (x * y) = magnusSeries x * magnusSeries y := by
  simp [magnusSeries]

private lemma magnusSeries_of {n : ℕ} (k : Fin n) :
    magnusSeries (FreeGroup.of k) = 1 + X k :=
  FreeGroup.coe_magnusHom_of ℤ k

private lemma coeff_one_magnusSeries {n : ℕ} (x : FreeGroup (Fin n)) :
    coeff 1 (magnusSeries x) = 1 :=
  coeff_one_coe_magnusUnitSubgroup (FreeGroup.magnusHom ℤ x)

private lemma shortlex_trans {n : ℕ} {u v w : FreeMonoid (Fin n)}
    (huv : List.Shortlex (· < ·) u.toList v.toList)
    (hvw : List.Shortlex (· < ·) v.toList w.toList) :
    List.Shortlex (· < ·) u.toList w.toList := by
  have : IsStrictTotalOrder (List (Fin n)) (List.Lex (· < ·)) :=
    { isStrictWeakOrder_of_isOrderConnected with }
  exact trans_of (Prod.Lex (· < ·) (List.Lex (· < ·))) huv hvw

private lemma length_le_of_not_shortlex {n : ℕ} {u v : FreeMonoid (Fin n)}
    (h : ¬ List.Shortlex (· < ·) v.toList u.toList) : u.toList.length ≤ v.toList.length :=
  by_contra fun hlt ↦ h (List.Shortlex.of_length_lt (Nat.lt_of_not_ge hlt))

/-- The shortlex Magnus bi-positive cone on `FreeGroup (Fin n)`: a nonidentity free-group element
`x` belongs to `magnusShortlexCone n` if and only if its integral Magnus word series
`magnusHom ℤ x` has strictly positive coefficient at the `List.Shortlex (· < ·)`-minimal nonempty
word with nonzero coefficient. -/
def magnusShortlexCone (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {x : FreeGroup (Fin n) | ∃ u₀ : FreeMonoid (Fin n), u₀ ≠ 1 ∧
    (∀ w : FreeMonoid (Fin n),
      List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
        coeff w (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) :
          (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ) = 0) ∧
    0 < coeff u₀ (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) :
      (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ)}

/-- Definitional formula for `FreeGroup.magnusShortlexCone`. -/
theorem magnusShortlexCone_def (n : ℕ) :
    magnusShortlexCone n =
      {x : FreeGroup (Fin n) | ∃ u₀ : FreeMonoid (Fin n), u₀ ≠ 1 ∧
        (∀ w : FreeMonoid (Fin n),
          List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
            coeff w (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) :
              (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ) = 0) ∧
        0 < coeff u₀ (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) :
          (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ)} :=
  (rfl)

/-- Membership criterion for `FreeGroup.magnusShortlexCone`. -/
@[grind =] theorem mem_magnusShortlexCone_iff {n : ℕ} {x : FreeGroup (Fin n)} :
    x ∈ magnusShortlexCone n ↔
      ∃ u₀ : FreeMonoid (Fin n), u₀ ≠ 1 ∧
        (∀ w : FreeMonoid (Fin n),
          List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
            coeff w (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) :
              (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ) = 0) ∧
        0 < coeff u₀ (((FreeGroup.magnusHom ℤ x : MagnusUnitGroup (Fin n)) :
          (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ) :=
  Iff.rfl

/-- Every endomorphism `φ : FreeGroup (Fin n) →* FreeGroup (Fin n)` mapping each basis generator
`FreeGroup.of k` to a conjugate of itself preserves `magnusShortlexCone n` (fixing both the
minimal nonempty word `u₀` and its positive leading coefficient). -/
theorem map_mem_magnusShortlexCone_of_conj_of {n : ℕ}
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ k : Fin n, ∃ w : FreeGroup (Fin n),
      φ (FreeGroup.of k) = w * FreeGroup.of k * w⁻¹)
    {x : FreeGroup (Fin n)} (hx : x ∈ magnusShortlexCone n) :
    φ x ∈ magnusShortlexCone n := by
  choose g hg using hφ
  let δ : Fin n → WordSeries (Fin n) ℤ := fun k ↦ magnusSeries (φ (FreeGroup.of k)) - 1
  have hδ_eq : ∀ k : Fin n, δ k = magnusSeries (g k) * X k * magnusSeries (g k)⁻¹ := by
    intro k
    have hinv : magnusSeries (g k) * magnusSeries (g k)⁻¹ = 1 := by
      rw [← magnusSeries_mul, mul_inv_cancel, magnusSeries_one]
    have hmul : magnusSeries (φ (FreeGroup.of k)) =
        1 + magnusSeries (g k) * X k * magnusSeries (g k)⁻¹ := by
      rw [hg k, magnusSeries_mul, magnusSeries_mul, magnusSeries_of, mul_add, mul_one, add_mul,
        hinv]
    simp [δ, hmul]
  have hδ0 : ∀ k : Fin n, coeff 1 (δ k) = 0 := by
    intro k
    rw [hδ_eq k, ← constantCoeff_apply, _root_.map_mul, _root_.map_mul, constantCoeff_X, mul_zero,
      zero_mul]
  have hδ1 : ∀ i j : Fin n, coeff (FreeMonoid.of j) (δ i) = if j = i then 1 else 0 := by
    intro i j
    have h1 : FreeMonoid.of j = FreeMonoid.of j * 1 := (mul_one _).symm
    rw [hδ_eq i, h1, ← coeff_leftDeriv, leftDeriv_mul, leftDeriv_mul, ← constantCoeff_apply]
    simp only [map_add, _root_.map_mul, constantCoeff_C, constantCoeff_X, mul_zero, zero_mul,
      zero_add, add_zero]
    have hc1 : constantCoeff (magnusSeries (g i)) = 1 :=
      constantCoeff_coe_magnusUnitSubgroup (FreeGroup.magnusHom ℤ (g i))
    have hc2 : constantCoeff (magnusSeries (g i)⁻¹) = 1 :=
      constantCoeff_coe_magnusUnitSubgroup (FreeGroup.magnusHom ℤ (g i)⁻¹)
    rw [hc1, hc2, one_mul, mul_one, constantCoeff_apply, coeff_leftDeriv, mul_one, coeff_X]
    simp [FreeMonoid.ext_iff]
  let Φ := substWordSeries δ hδ0
  let ΦUnit : MagnusUnitGroup (Fin n) →* MagnusUnitGroup (Fin n) :=
    { toFun u := ⟨Units.map Φ.toMonoidHom u.val,
        mem_magnusUnitSubgroup_iff.mpr <| by
          simp [constantCoeff_substWordSeries, Φ]⟩
      map_one' := Subtype.ext (_root_.map_one _)
      map_mul' u v := Subtype.ext (_root_.map_mul _ u.val v.val) }
  have hhom : (FreeGroup.magnusHom ℤ).comp φ = ΦUnit.comp (FreeGroup.magnusHom ℤ) := by
    refine FreeGroup.ext_hom _ _ fun k ↦ Subtype.ext (Units.ext ?_)
    change magnusSeries (φ (FreeGroup.of k)) = Φ (magnusSeries (FreeGroup.of k))
    rw [magnusSeries_of, map_add, _root_.map_one, substWordSeries_X]
    simp [δ]
  have hseries : ∀ z : FreeGroup (Fin n), magnusSeries (φ z) = Φ (magnusSeries z) := fun z ↦ by
    simpa [magnusSeries, ΦUnit] using
      congrArg (fun u : MagnusUnitGroup (Fin n) ↦
        ((u : (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ)) (DFunLike.congr_fun hhom z)
  rcases hx with ⟨u₀, hu₀, hmin, hpos⟩
  let f : WordSeries (Fin n) ℤ := magnusSeries x - 1
  have hf_vanish :
      ∀ v : FreeMonoid (Fin n), v.toList.length < u₀.toList.length → coeff v f = 0 := by
    intro v hvlen
    by_cases hv1 : v = 1
    · subst hv1
      simp [f, sub_eq_add_neg]
    · simp [f, sub_eq_add_neg, hmin v (List.Shortlex.of_length_lt hvlen) hv1, hv1]
  have hΦ_eq : ∀ w : FreeMonoid (Fin n), w ≠ 1 → w.toList.length ≤ u₀.toList.length →
      coeff w (magnusSeries (φ x)) = coeff w (magnusSeries x) := by
    intro w hw1 hwlen
    have hsplit : magnusSeries (φ x) = 1 + Φ f := by
      rw [hseries x]
      simp [f, map_sub]
    rw [hsplit, coeff_add, coeff_one,
      coeff_substWordSeries_eq_of_length_le hδ0 hδ1 hf_vanish hwlen]
    simp [f, sub_eq_add_neg, hw1]
  refine ⟨u₀, hu₀, fun w hw hw1 ↦ ?_, ?_⟩
  · have hwlen : w.toList.length ≤ u₀.toList.length :=
      length_le_of_not_shortlex fun hc ↦ _root_.asymm hw hc
    rw [hΦ_eq w hw1 hwlen]
    exact hmin w hw hw1
  · rw [hΦ_eq u₀ hu₀ le_rfl]
    exact hpos

private lemma coeff_magnusSeries_mul_eq_add {n : ℕ} {x y : FreeGroup (Fin n)}
    {u₀ w : FreeMonoid (Fin n)}
    (hx : ∀ v, List.Shortlex (· < ·) v.toList u₀.toList → v ≠ 1 → coeff v (magnusSeries x) = 0)
    (hw_le : ¬ List.Shortlex (· < ·) u₀.toList w.toList) (hw1 : w ≠ 1) :
    coeff w (magnusSeries (x * y)) = coeff w (magnusSeries x) + coeff w (magnusSeries y) := by
  have hwlen := length_le_of_not_shortlex hw_le
  have hne12 : ((1 : FreeMonoid (Fin n)), w) ≠ (w, 1) := fun h ↦ hw1 (congrArg Prod.fst h).symm
  rw [magnusSeries_mul, coeff_mul,
    ← Finset.add_sum_erase _ _ (by simp : ((1 : FreeMonoid (Fin n)), w) ∈ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, by simp⟩)]
  simp only [coeff_one_magnusSeries, one_mul, mul_one]
  have hrest : ∑ p ∈ ((Finset.mulAntidiagonal w).erase (1, w)).erase (w, 1),
      coeff p.1 (magnusSeries x) * coeff p.2 (magnusSeries y) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rcases Finset.mem_erase.mp hp with ⟨hpw, hp'⟩
      rcases Finset.mem_erase.mp hp' with ⟨hp1, hpm⟩
      have hmul := Finset.mem_mulAntidiagonal.mp hpm
      have hp1_ne : p.1 ≠ 1 := fun h0 ↦ hp1 (Prod.ext h0 (by simpa [h0] using hmul))
      have hp2_ne : p.2 ≠ 1 := fun h0 ↦ hpw (Prod.ext (by simpa [h0] using hmul) h0)
      have hp2_pos : 0 < p.2.toList.length :=
        List.length_pos_iff.mpr fun hnil ↦ hp2_ne (FreeMonoid.ext hnil)
      have hlen_eq := congrArg (fun u : FreeMonoid (Fin n) ↦ u.toList.length) hmul
      simp only [FreeMonoid.toList_mul, List.length_append] at hlen_eq
      rw [hx p.1 (List.Shortlex.of_length_lt (by omega)) hp1_ne, zero_mul]
  rw [hrest, add_zero, add_comm]

private lemma coeff_magnusSeries_inv_eq_zero {n : ℕ} {x : FreeGroup (Fin n)}
    {u₀ : FreeMonoid (Fin n)}
    (hu₀_min : ∀ w, List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
      coeff w (magnusSeries x) = 0) :
    ∀ w, List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
      coeff w (magnusSeries x⁻¹) = 0 := fun w ↦
  (InvImage.wf FreeMonoid.toList (List.Shortlex.wf wellFounded_lt)).induction
    (C := fun w ↦ List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
      coeff w (magnusSeries x⁻¹) = 0)
    w fun w ih hw_lt hw1 ↦ by
      have hprod : coeff w (magnusSeries x * magnusSeries x⁻¹) = 0 := by
        rw [← magnusSeries_mul, mul_inv_cancel, magnusSeries_one]
        simp [hw1]
      rw [coeff_mul, ← Finset.add_sum_erase _ _ (by simp : ((1 : FreeMonoid (Fin n)), w) ∈ _)]
        at hprod
      have herase : ∑ p ∈ (Finset.mulAntidiagonal w).erase (1, w),
          coeff p.1 (magnusSeries x) * coeff p.2 (magnusSeries x⁻¹) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rcases Finset.mem_erase.mp hp with ⟨hp1, hpm⟩
          have hmul := Finset.mem_mulAntidiagonal.mp hpm
          have hp1_ne : p.1 ≠ 1 := fun h0 ↦ hp1 (Prod.ext h0 (by simpa [h0] using hmul))
          have hp1_pos : 0 < p.1.toList.length :=
            List.length_pos_iff.mpr fun hnil ↦ hp1_ne (FreeMonoid.ext hnil)
          have hlen_eq := congrArg (fun u : FreeMonoid (Fin n) ↦ u.toList.length) hmul
          simp only [FreeMonoid.toList_mul, List.length_append] at hlen_eq
          by_cases hp2_eq : p.2 = 1
          · rw [(by simpa [hp2_eq] using hmul : p.1 = w), hu₀_min w hw_lt hw1, zero_mul]
          · have hp2_lt : List.Shortlex (· < ·) p.2.toList w.toList :=
              List.Shortlex.of_length_lt (by omega)
            have hp2_u₀ : List.Shortlex (· < ·) p.2.toList u₀.toList :=
              shortlex_trans hp2_lt hw_lt
            rw [ih p.2 hp2_lt hp2_u₀ hp2_eq, mul_zero]
      rw [herase, add_zero, coeff_one_magnusSeries, one_mul] at hprod
      exact hprod

/-- For every `n : ℕ`, `magnusShortlexCone n` is a bi-positive cone on `FreeGroup (Fin n)`. -/
theorem isBiPositiveCone_magnusShortlexCone (n : ℕ) :
    Group.IsBiPositiveCone (magnusShortlexCone n) := by
  refine ⟨⟨fun {x y} hx hy ↦ ?_, ?_, fun x ↦ ?_⟩, fun g {x} hx ↦ ?_⟩
  · rcases hx with ⟨u₁, hu₁, hmin₁, hpos₁⟩
    rcases hy with ⟨u₂, hu₂, hmin₂, hpos₂⟩
    rcases trichotomous_of (List.Shortlex (· < ·)) u₁.toList u₂.toList with h12 | heq | h21
    · refine ⟨u₁, hu₁, fun w hw hw1 ↦ ?_, ?_⟩
      · rw [coeff_magnusSeries_mul_eq_add hmin₁ (fun hc ↦ _root_.asymm hw hc) hw1,
          hmin₁ w hw hw1, hmin₂ w (shortlex_trans hw h12) hw1, add_zero]
      · rw [coeff_magnusSeries_mul_eq_add hmin₁ (irrefl_of (List.Shortlex (· < ·)) u₁.toList) hu₁,
          hmin₂ u₁ h12 hu₁, add_zero]
        exact hpos₁
    · obtain rfl := FreeMonoid.ext heq
      refine ⟨u₁, hu₁, fun w hw hw1 ↦ ?_, ?_⟩
      · rw [coeff_magnusSeries_mul_eq_add hmin₁ (fun hc ↦ _root_.asymm hw hc) hw1,
          hmin₁ w hw hw1, hmin₂ w hw hw1, add_zero]
      · rw [coeff_magnusSeries_mul_eq_add hmin₁ (irrefl_of (List.Shortlex (· < ·)) u₁.toList) hu₁]
        exact add_pos hpos₁ hpos₂
    · have hmin₁' : ∀ w, List.Shortlex (· < ·) w.toList u₂.toList → w ≠ 1 →
          coeff w (magnusSeries x) = 0 := fun w hw hw1 ↦
        hmin₁ w (shortlex_trans hw h21) hw1
      refine ⟨u₂, hu₂, fun w hw hw1 ↦ ?_, ?_⟩
      · rw [coeff_magnusSeries_mul_eq_add hmin₁' (fun hc ↦ _root_.asymm hw hc) hw1,
          hmin₁' w hw hw1, hmin₂ w hw hw1, add_zero]
      · rw [coeff_magnusSeries_mul_eq_add hmin₁'
            (irrefl_of (List.Shortlex (· < ·)) u₂.toList) hu₂,
          hmin₁ u₂ h21 hu₂, zero_add]
        exact hpos₂
  · rintro ⟨u₀, hu₀, _, hpos⟩
    have h0 : coeff u₀ (magnusSeries (1 : FreeGroup (Fin n))) = 0 := by
      rw [magnusSeries_one]; simp [hu₀]
    exact lt_irrefl (0 : ℤ) (h0 ▸ hpos)
  · by_cases hx1 : x = 1
    · exact Or.inl hx1
    · right
      let S : Set (FreeMonoid (Fin n)) := {w | w ≠ 1 ∧ coeff w (magnusSeries x) ≠ 0}
      have hSne : S.Nonempty := by
        by_contra hS
        rw [Set.not_nonempty_iff_eq_empty] at hS
        refine hx1 (FreeGroup.magnusHom_int_injective (Fin n) ?_)
        rw [_root_.map_one]
        refine Subtype.ext (Units.ext (WordSeries.ext fun w ↦ ?_))
        change coeff w (magnusSeries x) = coeff w (1 : WordSeries (Fin n) ℤ)
        rw [coeff_one]
        split_ifs with hw1
        · subst hw1; exact coeff_one_magnusSeries x
        · exact by_contra fun hne0 ↦ by
            have hwS : w ∈ S := ⟨hw1, hne0⟩
            rw [hS] at hwS
            exact hwS
      have hwf : WellFounded (fun u v : FreeMonoid (Fin n) ↦
          List.Shortlex (· < ·) u.toList v.toList) :=
        InvImage.wf FreeMonoid.toList (List.Shortlex.wf wellFounded_lt)
      let u₀ : FreeMonoid (Fin n) := hwf.min S hSne
      have hu₀_mem : u₀ ∈ S := hwf.min_mem S hSne
      have hu₀_min : ∀ w, List.Shortlex (· < ·) w.toList u₀.toList → w ≠ 1 →
          coeff w (magnusSeries x) = 0 :=
        fun w hw hw1 ↦ by_contra fun hne0 ↦ hwf.not_lt_min S ⟨hw1, hne0⟩ hw
      have hinv_min := coeff_magnusSeries_inv_eq_zero hu₀_min
      have hsum_zero : coeff u₀ (magnusSeries x) + coeff u₀ (magnusSeries x⁻¹) = 0 := by
        have h1 := coeff_magnusSeries_mul_eq_add (y := x⁻¹) hu₀_min
          (irrefl_of (List.Shortlex (· < ·)) u₀.toList) hu₀_mem.1
        rw [mul_inv_cancel, magnusSeries_one, coeff_one] at h1
        simp only [hu₀_mem.1, ↓reduceIte] at h1
        exact h1.symm
      rcases lt_trichotomy 0 (coeff u₀ (magnusSeries x)) with hpos | heq0 | hneg
      · exact Or.inl ⟨u₀, hu₀_mem.1, hu₀_min, hpos⟩
      · exact (hu₀_mem.2 heq0.symm).elim
      · exact Or.inr ⟨u₀, hu₀_mem.1, hinv_min,
          (eq_neg_of_add_eq_zero_right hsum_zero).symm ▸ neg_pos.mpr hneg⟩
  · exact map_mem_magnusShortlexCone_of_conj_of (MulAut.conj g).toMonoidHom
      (fun k ↦ ⟨g, rfl⟩) hx

end FreeMagnusCone

end FreeGroup

/-! ### 3. Coherent Bi-Positive Cones and Bi-Orderability of Finite Pure Braid Groups -/

namespace TauCeti.BraidGroup

section FinitePureBraidBiOrderability

/-- Every pure braid `p : pureSubgroup n` maps each free generator `FreeGroup.of k` under
`pureArtinRep n p` to a conjugate of itself in `FreeGroup (Fin n)`. -/
theorem exists_conj_pureArtinRep_of (n : ℕ) (p : pureSubgroup n) (k : Fin n) :
    ∃ w : FreeGroup (Fin n),
      pureArtinRep n p (FreeGroup.of k) = w * FreeGroup.of k * w⁻¹ := by
  obtain ⟨w, hw⟩ := exists_conj_artinRep_of n p.val k
  have hp : permHom n p.val = 1 := mem_pureSubgroup.mp p.property
  refine ⟨w, ?_⟩
  simpa [pureArtinRep_apply, hp] using hw

/-- The pure Artin representation `pureArtinRep n` preserves `FreeGroup.magnusShortlexCone n`. -/
theorem pureArtinRep_mem_magnusShortlexCone {n : ℕ} (p : pureSubgroup n) {x : FreeGroup (Fin n)}
    (hx : x ∈ FreeGroup.magnusShortlexCone n) :
    pureArtinRep n p x ∈ FreeGroup.magnusShortlexCone n :=
  FreeGroup.map_mem_magnusShortlexCone_of_conj_of (pureArtinRep n p).toMonoidHom
    (exists_conj_pureArtinRep_of n p) hx

private lemma prefixIncl_succ (m : ℕ) :
    prefixIncl m (m + 1) (Nat.le_succ m) = castSuccHom m :=
  hom_ext fun i ↦ by rw [prefixIncl_sigma, castSuccHom_sigma]

/-- Prefix strand inclusion `prefixIncl m n h : BraidGroup m →* BraidGroup n` (`m ≤ n`) is
injective. -/
theorem prefixIncl_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (prefixIncl m n h) := by
  induction h with
  | refl =>
    intro a b hab
    simpa only [prefixIncl_refl] using hab
  | @step k hmk ih =>
    have hcomp : prefixIncl m (k + 1) (Nat.le_succ_of_le hmk) =
        (castSuccHom k).comp (prefixIncl m k hmk) := by
      ext b
      rw [MonoidHom.comp_apply, ← prefixIncl_succ, prefixIncl_trans]
    rw [hcomp]
    exact (castSuccHom_injective k).comp ih

/-- Prefix strand inclusion preserves the Artin exponent sum for all `m ≤ n`. -/
theorem exponentSum_prefixIncl {m n : ℕ} (h : m ≤ n) (b : BraidGroup m) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (prefixIncl m n h b) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (m - 1)) b := by
  have hhom :
      (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))).comp (prefixIncl m n h) =
        ArtinGroup.exponentSum (CoxeterMatrix.A (m - 1)) :=
    BraidGroup.hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, prefixIncl_sigma, exponentSum_sigma, exponentSum_sigma]
  exact DFunLike.congr_fun hhom b

/-- Uniform strand inclusion restricted to pure braid subgroups
`pureSubgroup n →* pureSubgroup (n + 1)`. -/
def pureCastSuccHom (n : ℕ) : pureSubgroup n →* pureSubgroup (n + 1) where
  toFun p := ⟨castSuccHom n p.val, (mem_pureSubgroup_castSuccHom_iff p.val).mpr p.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' p q := Subtype.ext (map_mul _ p.val q.val)

/-- Definitional formula for `TauCeti.BraidGroup.pureCastSuccHom`. -/
theorem pureCastSuccHom_def (n : ℕ) (p : pureSubgroup n) :
    pureCastSuccHom n p =
        ⟨castSuccHom n p.val, (mem_pureSubgroup_castSuccHom_iff p.val).mpr p.property⟩ :=
  (rfl)

/-- Coercing `pureCastSuccHom n p` to `BraidGroup (n + 1)` applies `castSuccHom n` to `p.1`. -/
@[simp, grind =] theorem coe_pureCastSuccHom_apply {n : ℕ} (p : pureSubgroup n) :
    (pureCastSuccHom n p : BraidGroup (n + 1)) = castSuccHom n p.val := (rfl)

/-- `pureCastSuccHom n` is injective for every `n : ℕ`. -/
theorem pureCastSuccHom_injective (n : ℕ) : Function.Injective (pureCastSuccHom n) :=
  fun _ _ h ↦ Subtype.ext (castSuccHom_injective n (congrArg Subtype.val h))

/-- `pureBraidCombingEquiv n` maps `SemidirectProduct.inr p` to `pureCastSuccHom n p`. -/
@[simp, grind =] theorem pureBraidCombingEquiv_inr {n : ℕ} (p : pureSubgroup n) :
    pureBraidCombingEquiv n (SemidirectProduct.inr p) = pureCastSuccHom n p := by
  ext; simp [coe_pureBraidCombingEquiv_apply]

/-- `(pureBraidCombingEquiv n).symm` maps `pureCastSuccHom n p` to `SemidirectProduct.inr p`. -/
@[simp, grind =] theorem pureBraidCombingEquiv_symm_pureCastSuccHom {n : ℕ} (p : pureSubgroup n) :
    (pureBraidCombingEquiv n).symm (pureCastSuccHom n p) = SemidirectProduct.inr p :=
  (pureBraidCombingEquiv n).symm_apply_eq.mpr (pureBraidCombingEquiv_inr p).symm

/-- Prefix strand inclusion restricted to pure braid subgroups
`pureSubgroup m →* pureSubgroup n` (`m ≤ n`). -/
def purePrefixIncl (m n : ℕ) (h : m ≤ n) : pureSubgroup m →* pureSubgroup n where
  toFun p := ⟨prefixIncl m n h p.val, prefixIncl_mem_pureSubgroup h p.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' p q := Subtype.ext (map_mul _ p.val q.val)

/-- Definitional formula for `TauCeti.BraidGroup.purePrefixIncl`. -/
theorem purePrefixIncl_def (m n : ℕ) (h : m ≤ n) (p : pureSubgroup m) :
    purePrefixIncl m n h p =
        ⟨prefixIncl m n h p.val, prefixIncl_mem_pureSubgroup h p.property⟩ := (rfl)

/-- Coercing `purePrefixIncl m n h p` to `BraidGroup n` applies `prefixIncl m n h` to `p.1`. -/
@[simp, grind =] theorem coe_purePrefixIncl_apply {m n : ℕ} (h : m ≤ n) (p : pureSubgroup m) :
    (purePrefixIncl m n h p : BraidGroup n) = prefixIncl m n h p.val := (rfl)

/-- `purePrefixIncl n n le_rfl` is the identity on `pureSubgroup n`. -/
@[simp, grind =] theorem purePrefixIncl_refl (n : ℕ) (p : pureSubgroup n) :
    purePrefixIncl n n le_rfl p = p := Subtype.ext (prefixIncl_refl n p.val)

/-- `purePrefixIncl` composes transitively across `l ≤ m ≤ n`. -/
theorem purePrefixIncl_trans {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (p : pureSubgroup l) :
    purePrefixIncl m n hmn (purePrefixIncl l m hlm p) = purePrefixIncl l n (hlm.trans hmn) p :=
  Subtype.ext (prefixIncl_trans hlm hmn p.val)

/-- On consecutive strand counts, `purePrefixIncl m (m + 1)` coincides with `pureCastSuccHom m`.
-/
theorem purePrefixIncl_succ (m : ℕ) :
    purePrefixIncl m (m + 1) (Nat.le_succ m) = pureCastSuccHom m := by
  ext p; simp [prefixIncl_succ]

/-- `purePrefixIncl m n h` is injective for all `m ≤ n`. -/
theorem purePrefixIncl_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (purePrefixIncl m n h) :=
  fun _ _ heq ↦ Subtype.ext (prefixIncl_injective h (congrArg Subtype.val heq))

/-- Explicit recursive combing bi-positive cone on `pureSubgroup n`, trivial at `n = 0` and pulled
back along `(pureBraidCombingEquiv n).symm` from
`Group.semidirectBiPositiveCone (pureArtinRep n) (FreeGroup.magnusShortlexCone n)
(pureBiPositiveCone n)` at `n + 1`. -/
noncomputable def pureBiPositiveCone : (n : ℕ) → Set (pureSubgroup n)
  | 0 => ∅
  | n + 1 =>
    (pureBraidCombingEquiv n).symm ⁻¹'
      Group.semidirectBiPositiveCone (pureArtinRep n) (FreeGroup.magnusShortlexCone n)
        (pureBiPositiveCone n)

/-- At `n = 0`, `pureBiPositiveCone 0` is empty. -/
@[simp, grind =] theorem pureBiPositiveCone_zero : pureBiPositiveCone 0 = ∅ := (rfl)

/-- Recursive unfolding of `pureBiPositiveCone (n + 1)` via `pureBraidCombingEquiv n`. -/
theorem pureBiPositiveCone_succ (n : ℕ) :
    pureBiPositiveCone (n + 1) =
      (pureBraidCombingEquiv n).symm ⁻¹'
        Group.semidirectBiPositiveCone (pureArtinRep n) (FreeGroup.magnusShortlexCone n)
          (pureBiPositiveCone n) :=
  (rfl)

/-- For every `n : ℕ`, `pureBiPositiveCone n` is a bi-positive cone on `pureSubgroup n`. -/
theorem isBiPositiveCone_pureBiPositiveCone (n : ℕ) :
    Group.IsBiPositiveCone (pureBiPositiveCone n) := by
  induction n with
  | zero =>
    have : Subsingleton (BraidGroup 0) := subsingleton_of_le_one (Nat.zero_le 1)
    exact ⟨⟨fun _ _ ha _ ↦ False.elim ha, Set.notMem_empty 1,
      fun p ↦ Or.inl (Subsingleton.elim p 1)⟩, fun _ _ ha ↦ False.elim ha⟩
  | succ m ih =>
    rw [pureBiPositiveCone_succ]
    exact ((FreeGroup.isBiPositiveCone_magnusShortlexCone m).semidirectProduct ih
      (fun p _ hx ↦ pureArtinRep_mem_magnusShortlexCone p hx)).comap
      (pureBraidCombingEquiv m).symm.toMonoidHom (pureBraidCombingEquiv m).symm.injective

/-- **Kim–Rolfsen Theorem**: for every `n : ℕ`, the finite pure braid group `pureSubgroup n` is
bi-orderable. -/
theorem isBiOrderable_pureSubgroup (n : ℕ) : Group.IsBiOrderable (pureSubgroup n) :=
  Group.isBiOrderable_iff_exists_biPositiveCone.mpr
    ⟨pureBiPositiveCone n, isBiPositiveCone_pureBiPositiveCone n⟩

/-- Every finite pure braid group `pureSubgroup n` is left-orderable. -/
theorem isLeftOrderable_pureSubgroup (n : ℕ) : Group.IsLeftOrderable (pureSubgroup n) :=
  (isBiOrderable_pureSubgroup n).isLeftOrderable

/-- Every finite pure braid group `pureSubgroup n` is locally indicable. -/
theorem isLocallyIndicable_pureSubgroup (n : ℕ) : Group.IsLocallyIndicable (pureSubgroup n) :=
  (isBiOrderable_pureSubgroup n).isLocallyIndicable

/-- Every finite pure braid group `pureSubgroup n` has unique roots. -/
theorem hasUniqueRoots_pureSubgroup (n : ℕ) : HasUniqueRoots (pureSubgroup n) :=
  (isBiOrderable_pureSubgroup n).hasUniqueRoots

/-- `pureCastSuccHom n` strictly reflects and preserves membership in `pureBiPositiveCone`. -/
@[simp, grind =] theorem mem_pureBiPositiveCone_pureCastSuccHom_iff {n : ℕ} {p : pureSubgroup n} :
    pureCastSuccHom n p ∈ pureBiPositiveCone (n + 1) ↔ p ∈ pureBiPositiveCone n := by
  rw [pureBiPositiveCone_succ, Set.mem_preimage, pureBraidCombingEquiv_symm_pureCastSuccHom,
    Group.inr_mem_semidirectBiPositiveCone_iff
      (FreeGroup.isBiPositiveCone_magnusShortlexCone n).isLeftPositiveCone.one_notMem]

/-- `purePrefixIncl m n h` strictly reflects and preserves membership in `pureBiPositiveCone`. -/
@[simp, grind =] theorem mem_pureBiPositiveCone_purePrefixIncl_iff {m n : ℕ} (h : m ≤ n)
    {p : pureSubgroup m} :
    purePrefixIncl m n h p ∈ pureBiPositiveCone n ↔ p ∈ pureBiPositiveCone m := by
  induction h with
  | refl => simp
  | @step k hmk ih =>
    rw [← purePrefixIncl_trans hmk (Nat.le_succ k), purePrefixIncl_succ,
      mem_pureBiPositiveCone_pureCastSuccHom_iff, ih]

private lemma not_isBiOrderable_braidGroup_three : ¬ Group.IsBiOrderable (BraidGroup 3) := by
  have h01 : sigma (n := 3) 0 ≠ sigma (n := 3) 1 := fun h ↦ by
    have hp := congrArg (permHom 3) h
    rw [permHom_sigma, permHom_sigma] at hp
    exact (by decide : (0 : Fin 2) ≠ 1) (transposition_injective hp)
  have hx : halfTwist 3 * sigma (n := 3) 0 * (halfTwist 3)⁻¹ = sigma (n := 3) 1 := by
    have hm := halfTwist_mul_sigma 3 (0 : Fin 2)
    have hrev : (0 : Fin 2).rev = 1 := by decide
    rw [hrev] at hm
    exact mul_inv_eq_iff_eq_mul.mpr hm
  have hy : halfTwist 3 * sigma (n := 3) 1 * (halfTwist 3)⁻¹ = sigma (n := 3) 0 := by
    have hm := halfTwist_mul_sigma 3 (1 : Fin 2)
    have hrev : (1 : Fin 2).rev = 0 := by decide
    rw [hrev] at hm
    exact mul_inv_eq_iff_eq_mul.mpr hm
  exact Group.not_isBiOrderable_of_conj_swap (halfTwist 3) h01 hx hy

/-- For `n ≥ 3`, the full Artin braid group `BraidGroup n` is not bi-orderable (conjugation by the
3-strand Garside half-twist swaps `sigma 0` and `sigma 1`). -/
theorem not_isBiOrderable_braidGroup_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ Group.IsBiOrderable (BraidGroup n) := fun h ↦
  not_isBiOrderable_braidGroup_three
    (h.of_injective (prefixIncl 3 n hn) (prefixIncl_injective hn))

/-- Sharp bi-orderability characterization for finite-strand Artin braid groups: `BraidGroup n` is
bi-orderable if and only if `n ≤ 2`. -/
theorem isBiOrderable_braidGroup_iff {n : ℕ} :
    Group.IsBiOrderable (BraidGroup n) ↔ n ≤ 2 := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ not_isBiOrderable_braidGroup_of_three_le (by omega) h,
    fun hn ↦ ?_⟩
  rcases n with _ | _ | _ | m
  · have : Subsingleton (BraidGroup 0) := subsingleton_of_le_one (Nat.zero_le 1)
    exact Group.isBiOrderable_of_subsingleton
  · have : Subsingleton (BraidGroup 1) := subsingleton_of_le_one le_rfl
    exact Group.isBiOrderable_of_subsingleton
  · exact twoMulEquiv.isBiOrderable_iff.mpr Group.isBiOrderable_multiplicative_int
  · omega

end FinitePureBraidBiOrderability

end TauCeti.BraidGroup
