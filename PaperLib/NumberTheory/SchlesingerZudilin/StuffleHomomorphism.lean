module

public import PaperLib.NumberTheory.SchlesingerZudilin.Series
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Schlesinger–Zudilin Flat Chain Equivalence, Stuffle Homomorphism, and Bachmann's Conjectures

This module establishes the flat strictly decreasing chain representation of
Schlesinger–Zudilin multiple $q$-zeta series, proves the Hoffman–Ihara stuffle algebra
homomorphism theorem, studies the stuffle–duality kernel ideal, and formalizes Bachmann's
stuffle–duality and positive-index spanning conjectures.

## Main declarations

- `SchlesingerZudilin.flatChainTerm`, `SchlesingerZudilin.summable_flatChainTerm`,
  `SchlesingerZudilin.truncChainWord`, `SchlesingerZudilin.truncChainWord_szLetter_mul`,
  `SchlesingerZudilin.truncChainWord_szWordOfBlocks`,
  `SchlesingerZudilin.szZetaWord_eq_tsum_flatChain`,
  `SchlesingerZudilin.hasSum_flatChainTerm`: flat strictly decreasing chain representation for
  arbitrary admissible words.
- `SchlesingerZudilin.truncChainSeries`, `SchlesingerZudilin.truncChainSeries_szStuffle`,
  `SchlesingerZudilin.szZetaLinear_mul`, `SchlesingerZudilin.szZetaAlgHom`,
  `SchlesingerZudilin.szQMZVSubalgebra`: the Hoffman–Ihara stuffle algebra homomorphism
  $\zeta_q^{\mathrm{SZ}}$ and the $q$-MZV subalgebra $\mathcal{Z}_q$.
- `SchlesingerZudilin.szStuffleDualityIdeal`,
  `SchlesingerZudilin.szStuffleDualityIdeal_eq_span_mul_dual_sub`,
  `SchlesingerZudilin.szStuffleDualityIdeal_le_ker`, `SchlesingerZudilin.szWeightTwoRel`,
  `SchlesingerZudilin.u2_sub_u1u0_mem_ker_szZetaAlgHom`: the stuffle–duality ideal
  $I_{\ast,\tau} \subseteq \ker(\zeta_q^{\mathrm{SZ}})$ and explicit weight-$2$ witness.
- `SchlesingerZudilin.BachmannStuffleDualityConjecture`,
  `SchlesingerZudilin.szQuotEquivOfBachmann`, `SchlesingerZudilin.IsPositiveSZWord`,
  `SchlesingerZudilin.BachmannPositiveSpanConjecture`,
  `SchlesingerZudilin.positiveSpan_le_szQMZVSubalgebra`: Bachmann's open conjectures.

## References

* Benjamin Brindle, *Combinatorial interpretation of the Schlesinger-Zudilin stuffle product*,
  arXiv:2409.16966 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SchlesingerZudilin

open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Flat Strictly Decreasing Chain Equivalence -/

section FlatChainEquivalence

/-- Flat chain summand $\prod_{i=0}^{r-1} \mathrm{qGeomFactor}(\ell_i)^{s_i}$ on `SZWord`. -/
noncomputable def flatChainTerm (w : SZWord) (ℓ : StrictDecChain w.toList.length) :
    PowerSeries ℚ :=
  ∏ i : Fin w.toList.length, qGeomFactor (ℓ.val i) ^ w.toList[i.val]

lemma coeff_flatChainTerm_eq_zero_of_lt {w : SZWord} (hw : IsAdmissibleSZWord w) (hne : w ≠ 1)
    (ℓ : StrictDecChain w.toList.length) {N : ℕ}
    (hN : N < ℓ.val ⟨0, List.length_pos_iff.mpr
      fun h0 ↦ hne (FreeMonoid.toListEquiv.injective h0)⟩) :
    PowerSeries.coeff N (flatChainTerm w ℓ) = 0 := by
  have hr : 0 < w.toList.length :=
    List.length_pos_iff.mpr fun h0 ↦ hne (FreeMonoid.toListEquiv.injective h0)
  have hs0 : 1 ≤ w.toList[0] := by
    have hhead : w.toList.head? = some (w.toList[0]) := by
      rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem hr
    have h0ne : w.toList[0] ≠ 0 := fun hz ↦ by
      have hadm := (isAdmissibleSZWord_iff w).mp hw; rw [hhead, hz] at hadm; exact hadm rfl
    omega
  let b : Fin w.toList.length → ℕ := fun i ↦ if i.val = 0 then w.toList[0] * ℓ.val ⟨0, hr⟩ else 0
  have hsum : ℓ.val ⟨0, hr⟩ ≤ ∑ i : Fin w.toList.length, b i :=
    le_trans (Nat.le_mul_of_pos_left _ hs0) (by
      simpa [b] using Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨0, hr⟩))
  refine coeff_prod_eq_zero_of_lt_sum Finset.univ _ b (fun i _ n hn ↦ ?_) (lt_of_lt_of_le hN hsum)
  dsimp only [b] at hn; split_ifs at hn with hi0
  · obtain rfl : i = ⟨0, hr⟩ := Fin.ext hi0
    exact coeff_qGeomFactor_pow_eq_zero_of_lt (ℓ.property.1 ⟨0, hr⟩) hs0 hn
  · exact absurd hn (Nat.not_lt_zero n)

/-- Formal summability of `flatChainTerm w` for every admissible word `w`. -/
theorem summable_flatChainTerm {w : SZWord} (hw : IsAdmissibleSZWord w) :
    Summable (flatChainTerm w) := by
  by_cases hne : w = 1
  · subst hne
    exact summable_of_ne_finset_zero (s := {⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩})
      fun ℓ hℓ ↦ absurd (Subtype.ext (funext fun i ↦ i.elim0)) (Finset.mem_singleton.not.mp hℓ)
  · rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro N
    exact summable_of_hasFiniteSupport <|
      (boundedChainFinset w.toList.length N).finite_toSet.subset fun ℓ hℓ ↦ Finset.mem_coe.mpr <|
        mem_boundedChainFinset_of_head_le
          (List.length_pos_iff.mpr fun h0 ↦ hne (FreeMonoid.toListEquiv.injective h0)).ne' <| by
            by_contra hgt; exact hℓ (coeff_flatChainTerm_eq_zero_of_lt hw hne ℓ
              (Nat.lt_of_not_ge hgt))

/-- Truncated chain evaluation $Z_M(w)$ on `SZWord` at bound `M : ℕ`. -/
noncomputable def truncChainWord (M : ℕ) (w : SZWord) : PowerSeries ℚ :=
  ∑ ℓ ∈ boundedChainFinset w.toList.length M, flatChainTerm w ℓ

@[simp] lemma truncChainWord_one (M : ℕ) : truncChainWord M 1 = 1 := by
  change ∑ ℓ ∈ boundedChainFinset 0 M, _ = 1
  rw [show boundedChainFinset 0 M = {⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩} by
    ext ℓ; rw [mem_boundedChainFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ i ↦ i.elim0⟩,
    Finset.sum_singleton]; simp [flatChainTerm]

private lemma chainCons_strictAnti {r top : ℕ} (tail : StrictDecChain r)
    (htop : ∀ i : Fin r, tail.val i < top) : StrictAnti (Fin.cons top tail.val) := fun i j hij ↦ by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact absurd hij (lt_irrefl _)
  · simpa using htop j'
  · exact absurd hij (Nat.not_lt_zero _)
  · simpa using tail.property.2 (Fin.succ_lt_succ_iff.mp hij)

private lemma sum_boundedChainFinset_succ {α : Type*} [AddCommMonoid α] (d M : ℕ)
    (F : StrictDecChain (d + 1) → α) :
    ∑ m ∈ boundedChainFinset (d + 1) M, F m =
      ∑ l ∈ Finset.Icc 1 M, ∑ m' ∈ boundedChainFinset d (l - 1),
        if hl : 1 ≤ l ∧ ∀ i : Fin d, m'.val i ≤ l - 1 then
          F ⟨Fin.cons l m'.val, fun j ↦ Fin.cases hl.1 (fun i ↦ m'.property.1 i) j,
            chainCons_strictAnti m' fun i ↦ by have := hl.2 i; omega⟩ else 0 := by
  rw [show (∑ l ∈ Finset.Icc 1 M, ∑ m' ∈ boundedChainFinset d (l - 1), _) =
    ∑ p ∈ (Finset.Icc 1 M).sigma (fun l ↦ boundedChainFinset d (l - 1)),
      if hl : 1 ≤ p.1 ∧ ∀ i : Fin d, p.2.val i ≤ p.1 - 1 then
        F ⟨Fin.cons p.1 p.2.val, fun j ↦ Fin.cases hl.1 (fun i ↦ p.2.property.1 i) j,
          chainCons_strictAnti p.2 fun i ↦ by have := hl.2 i; omega⟩
      else 0 from Finset.sum_sigma' _ _ _]
  refine Finset.sum_bij'
    (fun m _ ↦ ⟨m.val 0, ⟨fun i ↦ m.val i.succ, fun i ↦ m.property.1 i.succ,
      fun _ _ h ↦ m.property.2 (Fin.succ_lt_succ_iff.mpr h)⟩⟩)
    (fun p hp ↦ ⟨Fin.cons p.1 p.2.val,
      fun j ↦ Fin.cases (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
        (fun i ↦ p.2.property.1 i) j,
      chainCons_strictAnti p.2 fun i ↦ by
        have := (mem_boundedChainFinset_iff.mp (Finset.mem_sigma.mp hp).2) i
        have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1; omega⟩)
    ?_ ?_ (fun m _ ↦ Subtype.ext (funext fun j ↦ by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩ <;> rfl))
    (fun _ _ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl)))) ?_
  · intro m hm; rw [Finset.mem_sigma, Finset.mem_Icc, mem_boundedChainFinset_iff]
    refine ⟨⟨m.property.1 0, (mem_boundedChainFinset_iff.mp hm) 0⟩, fun i ↦ ?_⟩
    dsimp only; have := m.property.2 (Fin.succ_pos i); omega
  · intro p hp; rcases Finset.mem_sigma.mp hp with ⟨hl, hm'⟩
    rw [Finset.mem_Icc] at hl; rw [mem_boundedChainFinset_iff]; intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact hl.2
    · change p.2.val i ≤ M; have := (mem_boundedChainFinset_iff.mp hm') i; omega
  · intro m _
    have hcond : 1 ≤ m.val 0 ∧ ∀ i : Fin d, m.val i.succ ≤ m.val 0 - 1 :=
      ⟨m.property.1 0, fun i ↦ by have := m.property.2 (Fin.succ_pos i); omega⟩
    dsimp only; rw [dite_eq_left hcond]; congr 1; apply Subtype.ext; ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩ <;> rfl

/-- Top-index recursion on `truncChainWord`:
$Z_M(u_a v) = \sum_{\ell = 1}^M \mathrm{qGeomFactor}(\ell)^a Z_{\ell - 1}(v)$. -/
theorem truncChainWord_szLetter_mul (M a : ℕ) (v : SZWord) :
    truncChainWord M (szLetter a * v) =
      ∑ l ∈ Finset.Icc 1 M, qGeomFactor l ^ a * truncChainWord (l - 1) v := by
  let r := v.toList.length
  have hlen : (szLetter a * v).toList.length = r + 1 := by simp [r]
  let castChain : StrictDecChain (szLetter a * v).toList.length ≃ StrictDecChain (r + 1) :=
    { toFun ℓ :=
        ⟨fun i ↦ ℓ.val (i.cast hlen.symm), fun _ ↦ ℓ.property.1 _, fun _ _ h ↦ ℓ.property.2 h⟩
      invFun ℓ := ⟨fun i ↦ ℓ.val (i.cast hlen), fun _ ↦ ℓ.property.1 _, fun _ _ h ↦ ℓ.property.2 h⟩
      left_inv ℓ := Subtype.ext (funext fun _ ↦ congrArg ℓ.val (Fin.ext rfl))
      right_inv ℓ := Subtype.ext (funext fun _ ↦ congrArg ℓ.val (Fin.ext rfl)) }
  have hcast_sum : truncChainWord M (szLetter a * v) =
      ∑ ℓ ∈ boundedChainFinset (r + 1) M, flatChainTerm (szLetter a * v) (castChain.symm ℓ) := by
    rw [truncChainWord]
    exact Finset.sum_bij' (fun ℓ _ ↦ castChain ℓ) (fun ℓ _ ↦ castChain.symm ℓ)
      (fun _ hℓ ↦ mem_boundedChainFinset_iff.mpr fun _ ↦ (mem_boundedChainFinset_iff.mp hℓ) _)
      (fun _ hℓ ↦ mem_boundedChainFinset_iff.mpr fun _ ↦ (mem_boundedChainFinset_iff.mp hℓ) _)
      (fun _ _ ↦ castChain.symm_apply_apply _) (fun _ _ ↦ castChain.apply_symm_apply _)
      (fun ℓ _ ↦ by rw [castChain.symm_apply_apply])
  rw [hcast_sum, sum_boundedChainFinset_succ]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [truncChainWord, Finset.mul_sum]; refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  rw [dite_eq_left ⟨(Finset.mem_Icc.mp hl).1, mem_boundedChainFinset_iff.mp hm'⟩]
  change (∏ i : Fin (szLetter a * v).toList.length,
      qGeomFactor ((Fin.cons l m'.val : Fin (r + 1) → ℕ) (i.cast hlen)) ^
        (szLetter a * v).toList[i.val]) =
      qGeomFactor l ^ a * ∏ i : Fin r, qGeomFactor (m'.val i) ^ v.toList[i.val]
  have hprod : (∏ i : Fin (szLetter a * v).toList.length,
      qGeomFactor ((Fin.cons l m'.val : Fin (r + 1) → ℕ) (i.cast hlen)) ^
        (szLetter a * v).toList[i.val]) =
      ∏ i : Fin (r + 1),
        qGeomFactor ((Fin.cons l m'.val : Fin (r + 1) → ℕ) i) ^ (szLetter a * v).toList[i.val] :=
    Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ ↦ rfl
  rw [hprod, Fin.prod_univ_succ]
  have h0 : (szLetter a * v).toList[0] = a := by simp
  have hsucc : ∀ i : Fin r, (szLetter a * v).toList[i.val + 1] = v.toList[i.val] := fun _ ↦ by simp
  simp only [Fin.val_zero, h0, Fin.cons_zero, Fin.val_succ, hsucc, Fin.cons_succ]

private lemma truncChainWord_zero_pow_mul :
    ∀ (z upper : ℕ) (v : SZWord),
      truncChainWord (upper - 1) (szLetter 0 ^ z * v) =
        if v = 1 then (Nat.choose (upper - 1) z : PowerSeries ℚ)
        else ∑ r ∈ Finset.Icc 1 (upper - 1),
          (Nat.choose (upper - r - 1) z : PowerSeries ℚ) *
            (qGeomFactor r ^ (v.toList.headD 0) *
              truncChainWord (r - 1) (FreeMonoid.ofList v.toList.tail))
  | 0, _, v => by
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, one_mul]
    by_cases hv : v = 1
    · subst hv; simp
    · rw [ite_eq_right hv]; cases hl : v.toList with
      | nil => exact absurd (FreeMonoid.toListEquiv.injective hl) hv
      | cons a tail =>
        have hv_eq : v = szLetter a * FreeMonoid.ofList tail :=
          FreeMonoid.toListEquiv.injective
            (by change v.toList = (szLetter a * FreeMonoid.ofList tail).toList; simp [hl])
        conv_lhs => rw [hv_eq, truncChainWord_szLetter_mul]
        rfl
  | z + 1, upper, v => by
    rw [pow_succ', mul_assoc, truncChainWord_szLetter_mul]; simp_rw [pow_zero, one_mul]
    rw [Finset.sum_congr rfl fun m _ ↦ truncChainWord_zero_pow_mul z m v]
    by_cases hv : v = 1
    · simp only [hv, ite_true]; rw [← Nat.cast_sum, sum_Icc_choose_sub_one]
    · simp only [hv, ite_false]
      let g (r : ℕ) : PowerSeries ℚ :=
        qGeomFactor r ^ (v.toList.headD 0) *
          truncChainWord (r - 1) (FreeMonoid.ofList v.toList.tail)
      change ∑ m ∈ Finset.Icc 1 (upper - 1),
          ∑ r ∈ Finset.Icc 1 (m - 1), (Nat.choose (m - r - 1) z : PowerSeries ℚ) * g r =
        ∑ r ∈ Finset.Icc 1 (upper - 1), (Nat.choose (upper - r - 1) (z + 1) : PowerSeries ℚ) * g r
      rw [Finset.sum_congr rfl fun m (hm : m ∈ Finset.Icc 1 (upper - 1)) ↦ show
          (∑ r ∈ Finset.Icc 1 (m - 1), (Nat.choose (m - r - 1) z : PowerSeries ℚ) * g r) =
          ∑ r ∈ Finset.Icc 1 (upper - 1),
            if r ≤ m - 1 then (Nat.choose (m - r - 1) z : PowerSeries ℚ) * g r else 0 by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext r; simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hm).2
          exact ⟨fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [show (∑ m ∈ Finset.Icc 1 (upper - 1),
          if r ≤ m - 1 then (Nat.choose (m - r - 1) z : PowerSeries ℚ) * g r else 0) =
          (∑ m ∈ Finset.Icc (r + 1) (upper - 1),
            (Nat.choose (m - r - 1) z : PowerSeries ℚ)) * g r by
        rw [Finset.sum_mul, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]; congr 1
      have hbij : (∑ m ∈ Finset.Icc (r + 1) (upper - 1),
          (Nat.choose (m - r - 1) z : PowerSeries ℚ)) =
          ∑ i ∈ Finset.Icc 1 (upper - r - 1), (Nat.choose (i - 1) z : PowerSeries ℚ) :=
        Finset.sum_bij' (fun m _ ↦ m - r) (fun i _ ↦ i + r)
          (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
          (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
      rw [hbij, ← Nat.cast_sum, sum_Icc_choose_sub_one]

private lemma szBlockTerm_cons (k : ℕ+) (z l : ℕ) (bs : List (ℕ+ × ℕ))
    (m' : StrictDecChain bs.length) (hl : 1 ≤ l) (hm' : ∀ i : Fin bs.length, m'.val i ≤ l - 1) :
    let m : StrictDecChain (bs.length + 1) :=
      ⟨Fin.cons l m'.val, fun j ↦ Fin.cases hl (fun i ↦ m'.property.1 i) j,
        chainCons_strictAnti m' fun i ↦ by have := hm' i; omega⟩
    szBlockTerm ((k, z) :: bs) m =
      ((Nat.choose (l - (if h : 0 < bs.length then m'.val ⟨0, h⟩ else 0) - 1) z : PowerSeries ℚ) *
        qGeomFactor l ^ k.val) * szBlockTerm bs m' := by
  intro m; rw [szBlockTerm_def, szBlockTerm_def]
  rw [show (∏ j : Fin (((k, z) :: bs).length),
      (Nat.choose (m.val j - chainNext m j - 1) (((k, z) :: bs)[j.val].2) : PowerSeries ℚ) *
        qGeomFactor (m.val j) ^ (((k, z) :: bs)[j.val].1.val)) =
      ∏ j : Fin (bs.length + 1),
        (Nat.choose (m.val j - chainNext m j - 1) (((k, z) :: bs)[j.val].2) : PowerSeries ℚ) *
          qGeomFactor (m.val j) ^ (((k, z) :: bs)[j.val].1.val) from rfl,
        Fin.prod_univ_succ]
  congr 1
  · have hc0 : chainNext m 0 = if h : 0 < bs.length then m'.val ⟨0, h⟩ else 0 := by
      simp only [chainNext_def, Fin.val_zero, zero_add]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [hc0]; rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hci : chainNext m i.succ = chainNext m' i := by
      simp only [chainNext_def, Fin.val_succ]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [hci]; rfl

private lemma sum_boundedChain_szBlockTerm_cons (M : ℕ) (k : ℕ+) (z : ℕ) (bs : List (ℕ+ × ℕ)) :
    ∑ m ∈ boundedChainFinset (((k, z) :: bs).length) M, szBlockTerm ((k, z) :: bs) m =
      ∑ l ∈ Finset.Icc 1 M, ∑ m' ∈ boundedChainFinset bs.length (l - 1),
        ((Nat.choose (l - (if h : 0 < bs.length then m'.val ⟨0, h⟩ else 0) - 1) z : PowerSeries ℚ) *
          qGeomFactor l ^ k.val) * szBlockTerm bs m' := by
  change ∑ m ∈ boundedChainFinset (bs.length + 1) M, szBlockTerm ((k, z) :: bs) m = _
  rw [sum_boundedChainFinset_succ]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hcond : 1 ≤ l ∧ ∀ i : Fin bs.length, m'.val i ≤ l - 1 :=
    ⟨(Finset.mem_Icc.mp hl).1, mem_boundedChainFinset_iff.mp hm'⟩
  rw [dite_eq_left hcond]; exact szBlockTerm_cons k z l bs m' hcond.1 hcond.2

private lemma boundedChainFinset_zero (M : ℕ) :
    boundedChainFinset 0 M = {⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩} := by
  ext m; rw [mem_boundedChainFinset_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ i ↦ i.elim0⟩

/-- Exact equality between `truncChainWord M (szWordOfBlocks bs)` and the truncated block sum. -/
theorem truncChainWord_szWordOfBlocks :
    ∀ (bs : List (ℕ+ × ℕ)) (M : ℕ),
      truncChainWord M (szWordOfBlocks bs) =
        ∑ m ∈ boundedChainFinset bs.length M, szBlockTerm bs m
  | [], M => by
    rw [szWordOfBlocks_nil, truncChainWord_one]; change 1 = ∑ m ∈ boundedChainFinset 0 M, _
    rw [boundedChainFinset_zero, Finset.sum_singleton, szBlockTerm_nil]
  | [(k, z)], M => by
    rw [sum_boundedChain_szBlockTerm_cons, szWordOfBlocks_cons, szWordOfBlocks_nil, mul_one,
      truncChainWord_szLetter_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hz1 := truncChainWord_zero_pow_mul z l 1
    rw [mul_one, ite_eq_left rfl] at hz1; rw [hz1]; change _ = ∑ m ∈ boundedChainFinset 0 (l - 1), _
    rw [boundedChainFinset_zero, Finset.sum_singleton]; simp [szBlockTerm_nil, mul_comm]
  | (k, z) :: (k', z') :: bs', M => by
    rw [sum_boundedChain_szBlockTerm_cons, szWordOfBlocks_cons, mul_assoc,
      truncChainWord_szLetter_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hvne : szWordOfBlocks ((k', z') :: bs') ≠ 1 := fun h1 ↦
      List.cons_ne_nil _ _ (szBlockEquiv.injective (Subtype.ext h1 :
        szBlockEquiv ((k', z') :: bs') = szBlockEquiv []))
    rw [truncChainWord_zero_pow_mul z l (szWordOfBlocks ((k', z') :: bs')),
      ite_eq_right hvne, Finset.mul_sum,
      show (szWordOfBlocks ((k', z') :: bs')).toList.headD 0 = k'.val by
        simp [szWordOfBlocks_cons, FreeMonoid.toList_mul],
      show FreeMonoid.ofList (szWordOfBlocks ((k', z') :: bs')).toList.tail =
        szLetter 0 ^ z' * szWordOfBlocks bs' from FreeMonoid.toListEquiv.injective (by
          change (FreeMonoid.ofList _).toList = _
          simp [szWordOfBlocks_cons, FreeMonoid.toList_mul]),
      show (∑ m' ∈ boundedChainFinset (((k', z') :: bs').length) (l - 1),
          ((Nat.choose (l - (if h : 0 < ((k', z') :: bs').length then m'.val ⟨0, h⟩ else 0) - 1) z :
              PowerSeries ℚ) * qGeomFactor l ^ k.val) *
            szBlockTerm ((k', z') :: bs') m') =
        ∑ r ∈ Finset.Icc 1 (l - 1),
          ((Nat.choose (l - r - 1) z : PowerSeries ℚ) * qGeomFactor l ^ k.val) *
            ∑ m'' ∈ boundedChainFinset bs'.length (r - 1),
              ((Nat.choose (r - (if h : 0 < bs'.length then m''.val ⟨0, h⟩ else 0) - 1) z' :
                  PowerSeries ℚ) * qGeomFactor r ^ k'.val) * szBlockTerm bs' m'' by
        change ∑ m' ∈ boundedChainFinset (bs'.length + 1) (l - 1), _ = _
        rw [sum_boundedChainFinset_succ]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m'' hm'' ↦ ?_
        have hcond : 1 ≤ r ∧ ∀ i : Fin bs'.length, m''.val i ≤ r - 1 :=
          ⟨(Finset.mem_Icc.mp hr).1, mem_boundedChainFinset_iff.mp hm''⟩
        rw [dite_eq_left hcond]; simp only [List.length_cons, Nat.succ_pos, dite_true]; congr 1
        exact szBlockTerm_cons k' z' r bs' m'' hcond.1 hcond.2]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hins : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; have := (Finset.mem_Icc.mp hr).1; omega
    rw [show qGeomFactor r ^ k'.val *
          truncChainWord (r - 1) (szLetter 0 ^ z' * szWordOfBlocks bs') =
        truncChainWord r (szWordOfBlocks ((k', z') :: bs')) -
          truncChainWord (r - 1) (szWordOfBlocks ((k', z') :: bs')) by
      rw [szWordOfBlocks_cons, mul_assoc, truncChainWord_szLetter_mul, truncChainWord_szLetter_mul,
        hins, Finset.sum_insert (by simp; omega), add_sub_cancel_right],
      truncChainWord_szWordOfBlocks ((k', z') :: bs') r,
      truncChainWord_szWordOfBlocks ((k', z') :: bs') (r - 1), ← show
        (∑ m'' ∈ boundedChainFinset bs'.length (r - 1),
          ((Nat.choose (r - (if h : 0 < bs'.length then m''.val ⟨0, h⟩ else 0) - 1) z' :
              PowerSeries ℚ) * qGeomFactor r ^ k'.val) * szBlockTerm bs' m'') =
          (∑ m' ∈ boundedChainFinset (((k', z') :: bs').length) r,
            szBlockTerm ((k', z') :: bs') m') -
          (∑ m' ∈ boundedChainFinset (((k', z') :: bs').length) (r - 1),
            szBlockTerm ((k', z') :: bs') m') by
      rw [sum_boundedChain_szBlockTerm_cons r k' z' bs',
        sum_boundedChain_szBlockTerm_cons (r - 1) k' z' bs',
        hins, Finset.sum_insert (by simp; omega), add_sub_cancel_right]]
    ring

/-- **Flat strictly decreasing chain equivalence** for admissible words. -/
theorem szZetaWord_eq_tsum_flatChain (w : {w : SZWord // IsAdmissibleSZWord w}) :
    szZetaWord w = ∑' ℓ : StrictDecChain w.val.toList.length, flatChainTerm w.val ℓ := by
  ext N
  rw [← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mp
    (summable_flatChainTerm w.property).hasSum N).tsum_eq]
  by_cases hw1 : w.val = 1
  · obtain rfl : w = ⟨1, isAdmissibleSZWord_one⟩ := Subtype.ext hw1
    let ℓ0 : StrictDecChain (1 : SZWord).toList.length :=
      ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    rw [szZetaWord_one, tsum_eq_single ℓ0
      (fun ℓ hℓ ↦ absurd (Subtype.ext (funext fun i ↦ i.elim0)) hℓ)]
    simp [flatChainTerm]
  · have hrhs : (∑' ℓ : StrictDecChain w.val.toList.length,
        PowerSeries.coeff N (flatChainTerm w.val ℓ)) =
        PowerSeries.coeff N (truncChainWord N w.val) := by
      rw [truncChainWord, map_sum]; refine tsum_eq_sum fun ℓ hℓ ↦
        coeff_flatChainTerm_eq_zero_of_lt w.property hw1 ℓ ?_
      by_contra hle; exact hℓ (mem_boundedChainFinset_of_head_le
        (List.length_pos_iff.mpr fun h0 ↦ hw1 (FreeMonoid.toListEquiv.injective h0)).ne'
        (not_lt.mp hle))
    let bs := szBlockEquiv.symm w
    have hw_eq : w = szBlockEquiv bs := (szBlockEquiv.apply_symm_apply w).symm
    have hbs : bs ≠ [] := fun h0 ↦ hw1 (by rw [hw_eq, h0]; rfl)
    have hw_val : w.val = szWordOfBlocks bs := congrArg Subtype.val hw_eq
    rw [hrhs, hw_val, truncChainWord_szWordOfBlocks, map_sum]
    conv_lhs => rw [hw_eq, szZetaWord_szBlockEquiv, coeff_szSeriesBlocks_eq_sum hbs]

/-- `HasSum` form of the flat strictly decreasing chain representation for admissible words. -/
theorem hasSum_flatChainTerm (w : {w : SZWord // IsAdmissibleSZWord w}) :
    HasSum (flatChainTerm w.val) (szZetaWord w) :=
  szZetaWord_eq_tsum_flatChain w ▸ (summable_flatChainTerm w.property).hasSum

end FlatChainEquivalence

/-! ### Section 2: Hoffman–Ihara Stuffle Homomorphism, $\mathcal{Z}_q$, and Stuffle–Duality Ideal -/

section StuffleHomomorphism

/-- $\mathbb{Q}$-linear lift $Z_M$ of the truncated flat chain sum `truncChainWord M`. -/
noncomputable def truncChainSeries (M : ℕ) : SZWordAlgebra →ₗ[ℚ] PowerSeries ℚ :=
  szLinearLift (truncChainWord M)

@[simp] lemma truncChainSeries_single (M : ℕ) (w : SZWord) (c : ℚ) :
    truncChainSeries M (MonoidAlgebra.single w c) = c • truncChainWord M w :=
  szLinearLift_single (truncChainWord M) w c

@[simp] lemma truncChainSeries_one (M : ℕ) : truncChainSeries M 1 = 1 := by
  change truncChainSeries M (MonoidAlgebra.single 1 1) = 1
  rw [truncChainSeries_single, one_smul, truncChainWord_one]

/-- Top-index recursion on `truncChainSeries` for arbitrary elements of `SZWordAlgebra`. -/
theorem truncChainSeries_szLetterAlg_mul (M a : ℕ) (f : SZWordAlgebra) :
    truncChainSeries M (szLetterAlg a * f) =
      ∑ l ∈ Finset.Icc 1 M, qGeomFactor l ^ a * truncChainSeries (l - 1) f := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.mul_sum, map_finsuppSum,
    Finset.sum_congr rfl fun l (_ : l ∈ Finset.Icc 1 M) ↦ by
      rw [map_finsuppSum, Finsupp.sum, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only; rw [szLetterAlg_def, MonoidAlgebra.single_mul_single, one_mul,
    truncChainSeries_single, truncChainWord_szLetter_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [truncChainSeries_single, mul_smul_comm]

private lemma truncChainSeries_szStuffle_single :
    ∀ (n : ℕ) (w₁ w₂ : SZWord) (_ : wordLen w₁ + wordLen w₂ = n) (M : ℕ),
      truncChainSeries M (szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single w₂ 1)) =
        truncChainSeries M (MonoidAlgebra.single w₁ 1) *
          truncChainSeries M (MonoidAlgebra.single w₂ 1)
  | 0, w₁, _, hlen, M => by
    obtain rfl : w₁ = 1 := wordLen_eq_zero_iff.mp (by omega)
    change truncChainSeries M (szStuffle 1 _) = truncChainSeries M 1 * _
    rw [szStuffle_one_left, truncChainSeries_one, one_mul]
  | n + 1, w₁, w₂, hlen, M => by
    cases hw₁ : w₁.toList with
    | nil =>
      obtain rfl : w₁ = 1 := FreeMonoid.toListEquiv.injective hw₁
      change truncChainSeries M (szStuffle 1 _) = truncChainSeries M 1 * _
      rw [szStuffle_one_left, truncChainSeries_one, one_mul]
    | cons a rest₁ =>
      cases hw₂ : w₂.toList with
      | nil =>
        obtain rfl : w₂ = 1 := FreeMonoid.toListEquiv.injective hw₂
        change truncChainSeries M (szStuffle _ 1) = _ * truncChainSeries M 1
        rw [szStuffle_one_right, truncChainSeries_one, mul_one]
      | cons b rest₂ =>
        let v₁ := FreeMonoid.ofList rest₁; let v₂ := FreeMonoid.ofList rest₂
        have hu_eq : w₁ = szLetter a * v₁ := FreeMonoid.toListEquiv.injective
          (by change w₁.toList = (szLetter a * v₁).toList; simp [hw₁, v₁])
        have hv_eq : w₂ = szLetter b * v₂ := FreeMonoid.toListEquiv.injective
          (by change w₂.toList = (szLetter b * v₂).toList; simp [hw₂, v₂])
        have hl1 : wordLen w₁ = wordLen v₁ + 1 := by
          rw [hu_eq, wordLen_mul, wordLen_szLetter, add_comm]
        have hl2 : wordLen w₂ = wordLen v₂ + 1 := by
          rw [hv_eq, wordLen_mul, wordLen_szLetter, add_comm]
        have hm1 : MonoidAlgebra.single w₁ (1 : ℚ) = szLetterAlg a * MonoidAlgebra.single v₁ 1 := by
          rw [hu_eq]; simp [szLetterAlg_def, MonoidAlgebra.single_mul_single]
        have hm2 : MonoidAlgebra.single w₂ (1 : ℚ) = szLetterAlg b * MonoidAlgebra.single v₂ 1 := by
          rw [hv_eq]; simp [szLetterAlg_def, MonoidAlgebra.single_mul_single]
        obtain ⟨n'', hn''⟩ : ∃ n'', n = n'' + 1 := ⟨n - 1, by omega⟩
        conv_lhs =>
          rw [hu_eq, hv_eq, szStuffle_letter_mul_single, ← hu_eq, ← hv_eq, map_add, map_add,
            truncChainSeries_szLetterAlg_mul, truncChainSeries_szLetterAlg_mul,
            truncChainSeries_szLetterAlg_mul]
        let F (l l' : ℕ) : PowerSeries ℚ :=
          (qGeomFactor l ^ a * truncChainSeries (l - 1) (MonoidAlgebra.single v₁ 1)) *
            (qGeomFactor l' ^ b * truncChainSeries (l' - 1) (MonoidAlgebra.single v₂ 1))
        have hgt : (∑ l ∈ Finset.Icc 1 M, qGeomFactor l ^ a *
            truncChainSeries (l - 1)
              (szStuffle (MonoidAlgebra.single v₁ 1) (MonoidAlgebra.single w₂ 1))) =
            ∑ l ∈ Finset.Icc 1 M, ∑ l' ∈ Finset.Icc 1 M, if l' < l then F l l' else 0 :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [truncChainSeries_szStuffle_single n v₁ w₂ (by omega) (l - 1), hm2,
              truncChainSeries_szLetterAlg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter,
              show (Finset.Icc 1 M).filter (· < l) = Finset.Icc 1 (l - 1) by
                ext; simp only [Finset.mem_filter, Finset.mem_Icc]
                have := (Finset.mem_Icc.mp hl).2; omega]
            exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [F]; ring
        have hlt : (∑ l' ∈ Finset.Icc 1 M, qGeomFactor l' ^ b *
            truncChainSeries (l' - 1)
              (szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single v₂ 1))) =
            ∑ l ∈ Finset.Icc 1 M, ∑ l' ∈ Finset.Icc 1 M, if l < l' then F l l' else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l' hl' ↦ ?_
          rw [truncChainSeries_szStuffle_single n w₁ v₂ (by omega) (l' - 1), hm1,
            truncChainSeries_szLetterAlg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_filter,
            show (Finset.Icc 1 M).filter (· < l') = Finset.Icc 1 (l' - 1) by
              ext; simp only [Finset.mem_filter, Finset.mem_Icc]
              have := (Finset.mem_Icc.mp hl').2; omega]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [F]; ring
        have heq : (∑ l ∈ Finset.Icc 1 M, qGeomFactor l ^ (a + b) *
            truncChainSeries (l - 1)
              (szStuffle (MonoidAlgebra.single v₁ 1) (MonoidAlgebra.single v₂ 1))) =
            ∑ l ∈ Finset.Icc 1 M, ∑ l' ∈ Finset.Icc 1 M, if l = l' then F l l' else 0 :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [truncChainSeries_szStuffle_single n'' v₁ v₂ (by omega) (l - 1),
              Finset.sum_ite_eq, ite_eq_left hl]
            dsimp only [F]; rw [pow_add]; ring
        rw [hgt, hlt, heq, show truncChainSeries M (MonoidAlgebra.single w₁ 1) *
            truncChainSeries M (MonoidAlgebra.single w₂ 1) =
            ∑ l ∈ Finset.Icc 1 M, ∑ l' ∈ Finset.Icc 1 M, F l l' by
          rw [hm1, hm2, truncChainSeries_szLetterAlg_mul, truncChainSeries_szLetterAlg_mul,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rcases lt_trichotomy l l' with h1 | rfl | h2
        · simp [h1, not_lt_of_gt h1, ne_of_lt h1]
        · simp
        · simp [h2, not_lt_of_gt h2, ne_of_gt h2]

/-- Truncated chain evaluation is a homomorphism for `szStuffle` on all of `SZWordAlgebra`. -/
theorem truncChainSeries_szStuffle (M : ℕ) (f g : SZWordAlgebra) :
    truncChainSeries M (szStuffle f g) = truncChainSeries M f * truncChainSeries M g := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g,
    Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g,
    Finsupp.sum, Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finsupp.sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show MonoidAlgebra.single u (f.coeff u) = f.coeff u • MonoidAlgebra.single u 1 by
      simp [MonoidAlgebra.smul_single],
    show MonoidAlgebra.single v (g.coeff v) = g.coeff v • MonoidAlgebra.single v 1 by
      simp [MonoidAlgebra.smul_single],
    LinearMap.map_smul₂, map_smul, map_smul, map_smul, map_smul, map_smul,
    truncChainSeries_szStuffle_single (wordLen u + wordLen v) u v rfl M,
    smul_mul_smul_comm, mul_smul]

private lemma coeff_truncChainSeries_eq_coeff_szZetaRaw {f : SZWordAlgebra}
    (hf : f ∈ AdmissibleSZSubmodule) {N M : ℕ} (hNM : N ≤ M) :
    PowerSeries.coeff N (truncChainSeries M f) = PowerSeries.coeff N (szZetaRaw f) := by
  rw [← MonoidAlgebra.sum_coeff_single f]; simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hadm : IsAdmissibleSZWord w :=
    mem_admissibleSZSubmodule_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  rw [truncChainSeries_single, szZetaRaw_single_of_admissible hadm, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul]; congr 1
  have hw_eq : (⟨w, hadm⟩ : {u // IsAdmissibleSZWord u}) =
      szBlockEquiv (szBlockEquiv.symm ⟨w, hadm⟩) := (szBlockEquiv.apply_symm_apply ⟨w, hadm⟩).symm
  have hw_val : w = szWordOfBlocks (szBlockEquiv.symm ⟨w, hadm⟩) := congrArg Subtype.val hw_eq
  conv_rhs => rw [hw_eq, szZetaWord_szBlockEquiv]
  conv_lhs => rw [hw_val, truncChainWord_szWordOfBlocks, map_sum]
  rcases hbs : szBlockEquiv.symm ⟨w, hadm⟩ with _ | ⟨kz, rest⟩
  · change ∑ m ∈ boundedChainFinset 0 M, _ = _; rw [boundedChainFinset_zero, Finset.sum_singleton]
    simp [szBlockTerm_nil, szSeriesBlocks_nil]
  · have hne_nil : kz :: rest ≠ [] := List.cons_ne_nil _ _
    rw [coeff_szSeriesBlocks_eq_sum hne_nil]; symm
    refine Finset.sum_subset (fun m hm ↦ mem_boundedChainFinset_iff.mpr fun j ↦
      le_trans ((mem_boundedChainFinset_iff.mp hm) j) hNM) fun m _ hmnot ↦ ?_
    apply coeff_szBlockTerm_eq_zero_of_lt hne_nil m; by_contra hle
    exact hmnot (mem_boundedChainFinset_of_head_le (List.length_pos_iff.mpr hne_nil).ne'
      (not_lt.mp hle))

/-- Multiplicativity of `szZetaLinear` under the stuffle product on `AdmissibleSZAlgebra`. -/
theorem szZetaLinear_mul (x y : AdmissibleSZAlgebra) :
    szZetaLinear (x * y) = szZetaLinear x * szZetaLinear y := by
  ext N; change PowerSeries.coeff N (szZetaRaw (szStuffle x.val.toRaw y.val.toRaw)) =
    PowerSeries.coeff N (szZetaRaw x.val.toRaw * szZetaRaw y.val.toRaw)
  rw [← coeff_truncChainSeries_eq_coeff_szZetaRaw
      (szStuffle_mem_admissibleSZSubmodule x.property y.property)
    (le_refl N), truncChainSeries_szStuffle N, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_truncChainSeries_eq_coeff_szZetaRaw x.property (by omega),
    coeff_truncChainSeries_eq_coeff_szZetaRaw y.property (by omega)]

/-- **Hoffman–Ihara stuffle algebra homomorphism** $\zeta_q^{\mathrm{SZ}}$ on
`AdmissibleSZAlgebra`. -/
noncomputable def szZetaAlgHom : AdmissibleSZAlgebra →ₐ[ℚ] PowerSeries ℚ where
  toFun := szZetaLinear
  map_one' := szZetaLinear_one
  map_mul' := szZetaLinear_mul
  map_zero' := szZetaLinear.map_zero
  map_add' := szZetaLinear.map_add
  commutes' _ := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, szZetaLinear_one, Algebra.algebraMap_eq_smul_one]

@[simp, grind =] lemma szZetaAlgHom_apply (x : AdmissibleSZAlgebra) :
    szZetaAlgHom x = szZetaLinear x := rfl

theorem szZetaAlgHom_szDualAlg (x : AdmissibleSZAlgebra) :
    szZetaAlgHom (szDualAlg x) = szZetaAlgHom x := szZetaLinear_szDualAlg x

/-- The $\mathbb{Q}$-subalgebra $\mathcal{Z}_q = \mathrm{im}(\zeta_q^{\mathrm{SZ}})$ of
Schlesinger–Zudilin multiple $q$-zeta series. -/
noncomputable def szQMZVSubalgebra : Subalgebra ℚ (PowerSeries ℚ) := szZetaAlgHom.range

lemma szQMZVSubalgebra_def : szQMZVSubalgebra = szZetaAlgHom.range := rfl

@[simp, grind =] lemma mem_szQMZVSubalgebra_iff {f : PowerSeries ℚ} :
    f ∈ szQMZVSubalgebra ↔ ∃ x : AdmissibleSZAlgebra, szZetaAlgHom x = f :=
  AlgHom.mem_range szZetaAlgHom

/-- The stuffle–duality ideal $I_{\ast,\tau} = \langle \tau(x) - x \rangle_\ast$. -/
noncomputable def szStuffleDualityIdeal : Ideal AdmissibleSZAlgebra :=
  Ideal.span (Set.range fun x : AdmissibleSZAlgebra ↦ szDualAlg x - x)

lemma szStuffleDualityIdeal_def :
    szStuffleDualityIdeal = Ideal.span (Set.range fun x : AdmissibleSZAlgebra ↦ szDualAlg x - x) :=
  rfl

/-- Linear spanning description of $I_{\ast,\tau}$. -/
theorem szStuffleDualityIdeal_eq_span_mul_dual_sub :
    szStuffleDualityIdeal.restrictScalars ℚ =
      Submodule.span ℚ
        {z : AdmissibleSZAlgebra | ∃ x y : AdmissibleSZAlgebra, z = y * (szDualAlg x - x)} := by
  let S : Set AdmissibleSZAlgebra :=
    {z | ∃ x y : AdmissibleSZAlgebra, z = y * (szDualAlg x - x)}
  let J : Ideal AdmissibleSZAlgebra :=
    { carrier := Submodule.span ℚ S, add_mem' := Submodule.add_mem _,
      zero_mem' := Submodule.zero_mem _,
      smul_mem' r z hz := by
        change r * z ∈ Submodule.span ℚ S
        refine Submodule.span_induction (fun _ ⟨x, y, heq⟩ ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
          (fun q u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu) hz
        rw [heq, ← mul_assoc]; exact Submodule.subset_span ⟨x, r * y, rfl⟩ }
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
  · exact (Ideal.span_le.mpr fun _ ⟨x, hx⟩ ↦ hx ▸
      Submodule.subset_span (s := S) ⟨x, 1, (one_mul _).symm⟩ : szStuffleDualityIdeal ≤ J) hz
  · rintro _ ⟨x, y, rfl⟩
    exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_range_self x))

/-- Soundness of stuffle–duality relations:
$I_{\ast,\tau} \subseteq \ker(\zeta_q^{\mathrm{SZ}})$. -/
theorem szStuffleDualityIdeal_le_ker :
    szStuffleDualityIdeal ≤ RingHom.ker szZetaAlgHom.toRingHom := by
  rw [szStuffleDualityIdeal_def, Ideal.span_le]; rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    szZetaAlgHom_szDualAlg, sub_self]

/-- The weight-$2$ duality relation element $u_2 - u_1 u_0$. -/
noncomputable def szWeightTwoRel : AdmissibleSZAlgebra :=
  admissibleWordAlg ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩ -
    admissibleWordAlg ⟨szLetter 1 * szLetter 0,
      isAdmissibleSZWord_szLetter_mul_of_pos Nat.one_pos _⟩

/-- $u_2 - u_1 u_0$ is nonzero in `AdmissibleSZAlgebra`. -/
theorem szWeightTwoRel_ne_zero : szWeightTwoRel ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun z : AdmissibleSZAlgebra ↦ z.val.toRaw.coeff (szLetter 2)) h0
  change (MonoidAlgebra.single (szLetter 2) (1 : ℚ) -
    MonoidAlgebra.single (szLetter 1 * szLetter 0) 1).coeff (szLetter 2) = 0 at hc
  simp [MonoidAlgebra.coeff_single, show szLetter 1 * szLetter 0 ≠ szLetter 2 from fun h ↦ by
    have := congrArg wordLen h; simp at this] at hc

/-- Explicit nontrivial witness: $u_2 - u_1 u_0 \in I_{\ast,\tau}$. -/
theorem u2_sub_u1u0_mem_szStuffleDualityIdeal : szWeightTwoRel ∈ szStuffleDualityIdeal := by
  let u₂ := admissibleWordAlg ⟨szLetter 2, isAdmissibleSZWord_szLetter_of_pos Nat.two_pos⟩
  exact (show szWeightTwoRel = -(szDualAlg u₂ - u₂) by
    dsimp only [szWeightTwoRel, u₂]
    rw [szDualAlg_admissibleWordAlg, szDualWord_szLetter_two, neg_sub]) ▸
    szStuffleDualityIdeal.neg_mem (Ideal.subset_span (Set.mem_range_self u₂))

/-- Explicit nontrivial kernel witness: $u_2 - u_1 u_0 \in \ker(\zeta_q^{\mathrm{SZ}})$. -/
theorem u2_sub_u1u0_mem_ker_szZetaAlgHom : szWeightTwoRel ∈ RingHom.ker szZetaAlgHom.toRingHom :=
  szStuffleDualityIdeal_le_ker u2_sub_u1u0_mem_szStuffleDualityIdeal

end StuffleHomomorphism

/-! ### Section 3: Bachmann's Stuffle–Duality and Positive-Index Spanning Conjectures -/

section BachmannConjectures

/-- **Bachmann's stuffle–duality conjecture** (H. Bachmann, 2014; W. Zudilin, *Multiple $q$-zeta
brackets*, *Mathematics* 3, 2015, Conjecture 1): $\ker(\zeta_q^{\mathrm{SZ}}) = I_{\ast,\tau}$. -/
def BachmannStuffleDualityConjecture : Prop :=
  RingHom.ker szZetaAlgHom.toRingHom = szStuffleDualityIdeal

lemma bachmannStuffleDualityConjecture_def :
    BachmannStuffleDualityConjecture =
      (RingHom.ker szZetaAlgHom.toRingHom = szStuffleDualityIdeal) := rfl

@[simp, grind =] lemma bachmannStuffleDualityConjecture_iff :
    BachmannStuffleDualityConjecture ↔
      RingHom.ker szZetaAlgHom.toRingHom = szStuffleDualityIdeal := Iff.rfl

/-- Conditional quotient $\mathbb{Q}$-algebra isomorphism under
`BachmannStuffleDualityConjecture`. -/
noncomputable def szQuotEquivOfBachmann (h : BachmannStuffleDualityConjecture) :
    (AdmissibleSZAlgebra ⧸ szStuffleDualityIdeal) ≃ₐ[ℚ] szQMZVSubalgebra :=
  (Ideal.quotientEquivAlgOfEq ℚ h.symm).trans (Ideal.quotientKerEquivRange szZetaAlgHom)

/-- Predicate characterizing purely positive-index (zero-free) Schlesinger–Zudilin words. -/
def IsPositiveSZWord (w : SZWord) : Prop := ∀ j ∈ w.toList, 0 < j

lemma isPositiveSZWord_def (w : SZWord) : IsPositiveSZWord w = (∀ j ∈ w.toList, 0 < j) := rfl

@[simp, grind =] lemma isPositiveSZWord_iff (w : SZWord) :
    IsPositiveSZWord w ↔ ∀ j ∈ w.toList, 0 < j := Iff.rfl

lemma isPositiveSZWord_one : IsPositiveSZWord 1 := by simp [isPositiveSZWord_iff]

/-- Every purely positive-index word is admissible ($w \in \mathcal{U}^{*,\circ}$). -/
lemma isAdmissibleSZWord_of_isPositiveSZWord {w : SZWord} (hw : IsPositiveSZWord w) :
    IsAdmissibleSZWord w := by
  rw [isAdmissibleSZWord_iff]; cases hl : w.toList with
  | nil => simp
  | cons a _ => simp [(hw a (by simp [hl])).ne']

/-- Unconditional inclusion of the positive-index span inside $\mathcal{Z}_q$. -/
theorem positiveSpan_le_szQMZVSubalgebra :
    Submodule.span ℚ
      {f : PowerSeries ℚ | ∃ (w : SZWord) (hw : IsPositiveSZWord w),
        f = szZetaAlgHom (admissibleWordAlg ⟨w, isAdmissibleSZWord_of_isPositiveSZWord hw⟩)} ≤
      Subalgebra.toSubmodule szQMZVSubalgebra :=
  Submodule.span_le.mpr fun _ ⟨_, _, hf⟩ ↦ hf ▸ AlgHom.mem_range_self szZetaAlgHom _

/-- **Bachmann's positive-index spanning conjecture** (H. Bachmann, *Interpolated $q$-analogues of
multiple zeta values and their connection to bi-brackets*, *J. Number Theory* 200, 2019,
Conjecture 4.3): $\mathcal{Z}_q$ is spanned over $\mathbb{Q}$ by purely positive-index series. -/
def BachmannPositiveSpanConjecture : Prop :=
  Subalgebra.toSubmodule szQMZVSubalgebra =
    Submodule.span ℚ
      {f : PowerSeries ℚ | ∃ (w : SZWord) (hw : IsPositiveSZWord w),
        f = szZetaAlgHom (admissibleWordAlg ⟨w, isAdmissibleSZWord_of_isPositiveSZWord hw⟩)}

lemma bachmannPositiveSpanConjecture_def :
    BachmannPositiveSpanConjecture = (Subalgebra.toSubmodule szQMZVSubalgebra =
      Submodule.span ℚ {f : PowerSeries ℚ | ∃ (w : SZWord) (hw : IsPositiveSZWord w),
        f = szZetaAlgHom (admissibleWordAlg ⟨w, isAdmissibleSZWord_of_isPositiveSZWord hw⟩)}) := rfl

@[simp, grind =] lemma bachmannPositiveSpanConjecture_iff :
    BachmannPositiveSpanConjecture ↔ Subalgebra.toSubmodule szQMZVSubalgebra =
      Submodule.span ℚ {f : PowerSeries ℚ | ∃ (w : SZWord) (hw : IsPositiveSZWord w),
        f = szZetaAlgHom (admissibleWordAlg ⟨w, isAdmissibleSZWord_of_isPositiveSZWord hw⟩)} :=
  Iff.rfl

end BachmannConjectures

end SchlesingerZudilin
