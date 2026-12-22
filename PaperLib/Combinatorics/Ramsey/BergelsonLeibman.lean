module

public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Bergelson--Leibman Polynomial van der Waerden Theorem

This module proves the quantitative multidimensional **Bergelson--Leibman polynomial van der
Waerden theorem** via **Walters' (2000) elementary combinatorial color-focusing induction**:

1. **Multiset descent on leading-coefficient signatures**: For a finite family `F` of nonzero
   zero-constant polynomial tuples `Fin ℓ → ℤ[X]`, we measure complexity by the multiset of
   degrees of distinct `(degree, leading-coefficient vector)` classes and descend in the
   well-founded Dershowitz--Manna multiset order (`Multiset.wellFounded_isDershowitzMannaLT`)
   after subtracting a minimal-degree polynomial tuple `q ∈ F` from finite shifts
   `p(y + s) - p(s)`.
2. **Color-focusing induction and multidimensional integer lattice theorem**: Using product
   colorings of bounded integer boxes, we build color-focused families of arbitrary length `t` and
   close by pigeonhole at `t = |κ| + 1`, yielding uniform quantitative bounds `(B, K)` on
   `Fin ℓ → ℤ` (`Combinatorics.exists_mono_poly_int_pi`).
3. **Abelian groups, integers, natural numbers, and finitary specializations**: Pulling back along
   linear combinations lifts the theorem with uniform coordinate bounds to arbitrary additive
   commutative groups (`Combinatorics.exists_mono_poly_addCommGroup`). Specializing to `ℤ`,
   nonnegative integer polynomials `ℕ[X]` (`Combinatorics.exists_mono_poly_nat`,
   `Combinatorics.exists_fin_mono_poly_nat`), and degree-1 multiples recovers quantitative
   van der Waerden progressions (`Combinatorics.exists_mono_poly_linear_nat`).
4. **Sharpness and concrete witnesses**: We verify sharpness of the zero-constant-term hypothesis
   (`Combinatorics.not_exists_mono_poly_const_one`) and finiteness of the color palette
   (`Combinatorics.not_exists_mono_poly_infinite_palette`), together with an explicit bounded
   two-color square-shift witness (`Combinatorics.exists_mono_square_shift_nat`).

## Main declarations

- `Combinatorics.exists_mono_poly_int_pi`: quantitative multidimensional Bergelson--Leibman
  polynomial van der Waerden theorem on `Fin ℓ → ℤ`.
- `Combinatorics.exists_mono_poly_addCommGroup`: quantitative polynomial van der Waerden theorem
  in arbitrary additive commutative groups with uniform coordinate bounds.
- `Combinatorics.exists_mono_poly_int`: quantitative one-dimensional polynomial van der Waerden
  theorem on `ℤ`.
- `Combinatorics.exists_mono_poly_nat`: quantitative polynomial van der Waerden theorem for
  zero-constant polynomials in `ℕ[X]`.
- `Combinatorics.exists_fin_mono_poly_nat`: finitary polynomial van der Waerden theorem on
  `Fin N` for zero-constant polynomials in `ℕ[X]`.
- `Combinatorics.exists_mono_poly_linear_nat`: degree-1 specialization recovering quantitative
  monochromatic arithmetic progressions on `ℕ`.
- `Combinatorics.not_exists_mono_poly_const_one`: sharpness counterexample showing that dropping
  the zero-constant-term hypothesis fails for `p(X) = 1` on `Fin 2`.
- `Combinatorics.not_exists_mono_poly_infinite_palette`: sharpness counterexample showing that
  dropping finiteness of the color palette fails for `p(X) = X` on `ℕ`.
- `Combinatorics.exists_mono_square_shift_nat`: explicit concrete two-color square-shift witness
  `c a = c (a + d ^ 2)` with `a ≤ 3` and `1 ≤ d ≤ 2`.

## References

* Ryan Alweiss, *Monochromatic Sums and Products over $\mathbb{Q}$*, arXiv:2307.08901 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Multiset descent and polynomial tuple leading-coefficient signatures -/

private lemma isDershowitzMannaLT_of_count_lt {M N : Multiset ℕ} {k₀ : ℕ}
    (hk₀ : M.count k₀ < N.count k₀) (hgt : ∀ k, k₀ < k → M.count k ≤ N.count k) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M ∩ N, M - N, N - M, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have hpos : 0 < (N - M).count k₀ := by
      rw [Multiset.count_sub]
      omega
    have hmem : k₀ ∈ N - M := Multiset.count_pos.mp hpos
    rw [hZ] at hmem
    exact Multiset.notMem_zero k₀ hmem
  · ext k
    rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  · ext k
    rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  · intro y hy
    have hpos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at hpos
    have hlt : y < k₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with h | rfl
      · exact absurd (hgt y h) (by omega)
      · omega
    refine ⟨k₀, ?_, hlt⟩
    exact Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)

private lemma map_fst_count_eq_card {β : Type*} (s : Finset (ℕ × β)) (k : ℕ) :
    (s.val.map Prod.fst).count k = (s.filter (fun x ↦ x.1 = k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : a.1 = k
    · have ha' : a ∉ s.filter (fun x ↦ x.1 = k) := fun hx ↦ ha (Finset.mem_filter.mp hx).1
      simp [h, Finset.card_insert_of_notMem ha', ih]
    · simp [h, Ne.symm h, ih]

private def evalTuple {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (x : ℤ) : Fin ℓ → ℤ :=
  fun j ↦ (p j).eval x

private def IsZeroConst {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) : Prop :=
  ∀ j, (p j).eval 0 = 0

private noncomputable def tupleNatDeg {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) : ℕ :=
  Finset.univ.sup (fun j ↦ (p j).natDegree)

private noncomputable def coeffTuple {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (k : ℕ) : Fin ℓ → ℤ :=
  fun j ↦ (p j).coeff k

private noncomputable def shiftPoly (p : Polynomial ℤ) (s : ℤ) : Polynomial ℤ :=
  p.comp (Polynomial.X + Polynomial.C s) - Polynomial.C (p.eval s)

private noncomputable def shiftSub {ℓ : ℕ} (q p : Fin ℓ → Polynomial ℤ) (s : ℤ) :
    Fin ℓ → Polynomial ℤ :=
  fun j ↦ shiftPoly (p j) s - q j

private noncomputable def leadSet {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) :
    Finset (ℕ × (Fin ℓ → ℤ)) := by
  classical
  exact (F.filter (· ≠ 0)).image (fun p ↦ (tupleNatDeg p, coeffTuple p (tupleNatDeg p)))

private noncomputable def leadVecs {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) (k : ℕ) :
    Finset (Fin ℓ → ℤ) := by
  classical
  exact (F.filter (fun p ↦ p ≠ 0 ∧ tupleNatDeg p = k)).image (fun p ↦ coeffTuple p k)

private noncomputable def polyWeight {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) : Multiset ℕ :=
  (leadSet F).val.map Prod.fst

private lemma natDegree_le_tupleNatDeg {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (j : Fin ℓ) :
    (p j).natDegree ≤ tupleNatDeg p :=
  Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ j)

private lemma tupleNatDeg_le_iff {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {d : ℕ} :
    tupleNatDeg p ≤ d ↔ ∀ j, (p j).natDegree ≤ d := by
  simp [tupleNatDeg]

private lemma tupleNatDeg_pos_of_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ}
    (h0 : IsZeroConst p) (hne : p ≠ 0) : 0 < tupleNatDeg p := by
  by_contra hd
  have hd0 : tupleNatDeg p = 0 := Nat.eq_zero_of_not_pos hd
  apply hne
  funext j
  have hj : (p j).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ natDegree_le_tupleNatDeg p j)
  have hC : p j = Polynomial.C ((p j).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hj
  have hc0 : (p j).coeff 0 = 0 := by
    have hev := h0 j
    rw [hC, Polynomial.eval_C] at hev
    exact hev
  rw [hC, hc0, map_zero]
  rfl

private lemma coeffTuple_tupleNatDeg_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} (hne : p ≠ 0) :
    coeffTuple p (tupleNatDeg p) ≠ 0 := by
  have hne_univ : (Finset.univ : Finset (Fin ℓ)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext j
    exact absurd (Finset.mem_univ j) (by rw [hemp]; exact Finset.notMem_empty j)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i ↦ (p i).natDegree)
  by_cases hpj : p j = 0
  · have hdeg0 : tupleNatDeg p = 0 := by rw [tupleNatDeg, hj, hpj, Polynomial.natDegree_zero]
    have hne_some : ∃ i, p i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hne_some
    have hi_deg : (p i).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hdeg0 ▸ natDegree_le_tupleNatDeg p i)
    intro hc0
    have hci : (p i).coeff 0 = 0 := by
      have := congrFun hc0 i
      simpa [coeffTuple, hdeg0] using this
    have hlead : (p i).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hi_deg, hci]
    exact hi (Polynomial.leadingCoeff_eq_zero.mp hlead)
  · intro hc0
    have hcj : (p j).coeff (p j).natDegree = 0 := by
      have := congrFun hc0 j
      simpa [coeffTuple, tupleNatDeg, hj] using this
    exact hpj (Polynomial.leadingCoeff_eq_zero.mp hcj)

private lemma coeffTuple_eq_zero_of_gt {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {k : ℕ}
    (hk : tupleNatDeg p < k) : coeffTuple p k = 0 := by
  funext j
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_tupleNatDeg p j) hk)

private lemma tupleNatDeg_eq_of_le_of_coeffTuple_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {d : ℕ}
    (hle : tupleNatDeg p ≤ d) (hne : coeffTuple p d ≠ 0) : tupleNatDeg p = d := by
  by_contra hne_deg
  exact hne (coeffTuple_eq_zero_of_gt (lt_of_le_of_ne hle hne_deg))

private lemma shiftPoly_eval (p : Polynomial ℤ) (s x : ℤ) :
    (shiftPoly p s).eval x = p.eval (x + s) - p.eval s := by
  simp [shiftPoly, Polynomial.eval_comp]

private lemma shiftPoly_eval_zero (p : Polynomial ℤ) (s : ℤ) :
    (shiftPoly p s).eval 0 = 0 := by
  simp [shiftPoly_eval]

private lemma natDegree_comp_X_add_C (p : Polynomial ℤ) (s : ℤ) :
    (p.comp (Polynomial.X + Polynomial.C s)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

private lemma natDegree_shiftPoly_le (p : Polynomial ℤ) (s : ℤ) :
    (shiftPoly p s).natDegree ≤ p.natDegree := by
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  rw [natDegree_comp_X_add_C, Polynomial.natDegree_C]
  exact max_le le_rfl (Nat.zero_le _)

private lemma coeff_shiftPoly_of_natDegree_le {p : Polynomial ℤ} {s : ℤ} {k : ℕ}
    (hk : 0 < k) (hdeg : p.natDegree ≤ k) :
    (shiftPoly p s).coeff k = p.coeff k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  rw [shiftPoly, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero hk0, sub_zero]
  rcases lt_or_eq_of_le hdeg with hlt | rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_comp_X_add_C]),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  · have hdeg_comp : (p.comp (Polynomial.X + Polynomial.C s)).natDegree = p.natDegree :=
      natDegree_comp_X_add_C p s
    have hX : (Polynomial.X + Polynomial.C s).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero
    have hlead := Polynomial.leadingCoeff_comp (p := p) (q := Polynomial.X + Polynomial.C s) hX
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg_comp,
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one] at hlead
    exact hlead

private lemma shiftSub_isZeroConst {ℓ : ℕ} {q p : Fin ℓ → Polynomial ℤ}
    (hq : IsZeroConst q) (s : ℤ) : IsZeroConst (shiftSub q p s) := by
  intro j
  simp [shiftSub, shiftPoly_eval_zero, hq j]

private lemma shiftSub_evalTuple {ℓ : ℕ} (q p : Fin ℓ → Polynomial ℤ) (s y : ℤ) (j : Fin ℓ) :
    evalTuple (shiftSub q p s) y j = (p j).eval (y + s) - (p j).eval s - (q j).eval y := by
  simp [evalTuple, shiftSub, shiftPoly_eval]

private lemma shiftSub_of_gt {ℓ : ℕ} {q p : Fin ℓ → Polynomial ℤ} (s : ℤ)
    (hlt : tupleNatDeg q < tupleNatDeg p) (hp_ne : p ≠ 0) :
    tupleNatDeg (shiftSub q p s) = tupleNatDeg p ∧
    coeffTuple (shiftSub q p s) (tupleNatDeg p) = coeffTuple p (tupleNatDeg p) := by
  set d := tupleNatDeg p
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hle : tupleNatDeg (shiftSub q p s) ≤ d := by
    rw [tupleNatDeg_le_iff]
    intro j
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_shiftPoly_le (p j) s) (natDegree_le_tupleNatDeg p j)
    · exact le_trans (natDegree_le_tupleNatDeg q j) (le_of_lt hlt)
  have hcoeff : coeffTuple (shiftSub q p s) d = coeffTuple p d := by
    funext j
    simp only [coeffTuple, shiftSub, Polynomial.coeff_sub]
    rw [coeff_shiftPoly_of_natDegree_le hd_pos (natDegree_le_tupleNatDeg p j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_tupleNatDeg q j) hlt),
      sub_zero]
  have hdeg : tupleNatDeg (shiftSub q p s) = d :=
    tupleNatDeg_eq_of_le_of_coeffTuple_ne_zero hle (hcoeff ▸ coeffTuple_tupleNatDeg_ne_zero hp_ne)
  exact ⟨hdeg, hcoeff⟩

private lemma shiftSub_of_eq {ℓ : ℕ} {q p : Fin ℓ → Polynomial ℤ} (s : ℤ)
    (hq_pos : 0 < tupleNatDeg q) (heq : tupleNatDeg p = tupleNatDeg q) :
    tupleNatDeg (shiftSub q p s) ≤ tupleNatDeg q ∧
    coeffTuple (shiftSub q p s) (tupleNatDeg q) =
      coeffTuple p (tupleNatDeg q) - coeffTuple q (tupleNatDeg q) := by
  set k₀ := tupleNatDeg q
  have hle : tupleNatDeg (shiftSub q p s) ≤ k₀ := by
    rw [tupleNatDeg_le_iff]
    intro j
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_shiftPoly_le (p j) s) (heq ▸ natDegree_le_tupleNatDeg p j)
    · exact natDegree_le_tupleNatDeg q j
  have hcoeff : coeffTuple (shiftSub q p s) k₀ = coeffTuple p k₀ - coeffTuple q k₀ := by
    funext j
    simp only [coeffTuple, shiftSub, Pi.sub_apply, Polynomial.coeff_sub]
    rw [coeff_shiftPoly_of_natDegree_le hq_pos (heq ▸ natDegree_le_tupleNatDeg p j)]
  exact ⟨hle, hcoeff⟩

private lemma polyWeight_count_eq_card_leadVecs {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ)) (k : ℕ) :
    (polyWeight F).count k = (leadVecs F k).card := by
  classical
  rw [polyWeight, map_fst_count_eq_card]
  have himg : ((leadSet F).filter (fun x ↦ x.1 = k)).image Prod.snd = leadVecs F k := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, leadSet, leadVecs, Prod.exists]
    constructor
    · rintro ⟨d, w, ⟨⟨p, ⟨hpF, hpne⟩, hp_eq⟩, rfl⟩, rfl⟩
      rcases Prod.mk.inj hp_eq with ⟨hdeg, hcoeff⟩
      exact ⟨p, ⟨hpF, hpne, hdeg⟩, hdeg ▸ hcoeff⟩
    · rintro ⟨p, ⟨hpF, hpne, hdeg⟩, rfl⟩
      exact ⟨k, coeffTuple p k, ⟨⟨p, ⟨hpF, hpne⟩, by simp [hdeg]⟩, rfl⟩, rfl⟩
  rw [← himg]
  symm
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact Prod.ext (hx'.trans hy'.symm) hxy

private lemma polyWeight_shiftSub_lt {ℓ : ℕ}
    {F : Finset (Fin ℓ → Polynomial ℤ)}
    (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    {q : Fin ℓ → Polynomial ℤ} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F, tupleNatDeg q ≤ tupleNatDeg p)
    (S : Finset ℤ) [DecidableEq (Fin ℓ → Polynomial ℤ)] :
    let G := ((F ×ˢ S).image (fun ps ↦ shiftSub q ps.1 ps.2)).erase 0
    Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) := by
  classical
  set G := ((F ×ˢ S).image (fun ps ↦ shiftSub q ps.1 ps.2)).erase 0
  set k₀ := tupleNatDeg q
  have hq_ne : q ≠ 0 := (hF q hqF).1
  have hq_pos : 0 < k₀ := tupleNatDeg_pos_of_ne_zero (hF q hqF).2 hq_ne
  refine isDershowitzMannaLT_of_count_lt (k₀ := k₀) ?_ ?_
  · rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    have hq_mem : coeffTuple q k₀ ∈ leadVecs F k₀ := by
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
      exact ⟨q, ⟨hqF, hq_ne, rfl⟩, rfl⟩
    have hsub : (leadVecs G k₀).image (fun v ↦ v + coeffTuple q k₀) ⊆
        (leadVecs F k₀).erase (coeffTuple q k₀) := by
      intro w hw
      simp only [Finset.mem_image, leadVecs, Finset.mem_filter] at hw
      rcases hw with ⟨v, ⟨g, ⟨hgG, hg_ne, hg_deg⟩, rfl⟩, rfl⟩
      have hg_img := (Finset.mem_erase.mp hgG).2
      rw [Finset.mem_image] at hg_img
      rcases hg_img with ⟨⟨p, s⟩, hps, rfl⟩
      have hpF : p ∈ F := (Finset.mem_product.mp hps).1
      have hp_ne : p ≠ 0 := (hF p hpF).1
      have hp_deg_eq : tupleNatDeg p = k₀ := by
        rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
        · have hdeg := (shiftSub_of_gt s hlt hp_ne).1
          dsimp only at hg_deg
          omega
        · exact heq.symm
      have hshift := shiftSub_of_eq s hq_pos hp_deg_eq
      have hv_eq : coeffTuple (shiftSub q p s) k₀ + coeffTuple q k₀ = coeffTuple p k₀ := by
        rw [hshift.2, sub_add_cancel]
      rw [hv_eq, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hpeq
        have hzero : coeffTuple (shiftSub q p s) k₀ = 0 := by rw [hshift.2, hpeq, sub_self]
        exact coeffTuple_tupleNatDeg_ne_zero hg_ne (hg_deg.symm ▸ hzero)
      · simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
        exact ⟨p, ⟨hpF, hp_ne, hp_deg_eq⟩, rfl⟩
    have hcard_le : (leadVecs G k₀).card ≤ ((leadVecs F k₀).erase (coeffTuple q k₀)).card := by
      rw [← Finset.card_image_of_injective (leadVecs G k₀) (add_left_injective (coeffTuple q k₀))]
      exact Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hq_mem)
  · intro k hk
    rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    refine Finset.card_le_card ?_
    intro v hv
    simp only [leadVecs, Finset.mem_image, Finset.mem_filter] at hv ⊢
    rcases hv with ⟨g, ⟨hgG, -, hg_deg⟩, rfl⟩
    have hg_img := (Finset.mem_erase.mp hgG).2
    rw [Finset.mem_image] at hg_img
    rcases hg_img with ⟨⟨p, s⟩, hps, rfl⟩
    have hpF : p ∈ F := (Finset.mem_product.mp hps).1
    have hp_ne : p ≠ 0 := (hF p hpF).1
    rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
    · have ⟨hdeg, hcoeff⟩ := shiftSub_of_gt s hlt hp_ne
      dsimp only at hg_deg
      have hp_deg : tupleNatDeg p = k := hdeg.symm.trans hg_deg
      refine ⟨p, ⟨hpF, hp_ne, hp_deg⟩, ?_⟩
      rw [← hp_deg, ← hcoeff, hp_deg]
    · have hle := (shiftSub_of_eq s hq_pos heq.symm).1
      dsimp only at hg_deg
      omega

/-! ### 2. Color-focusing induction and Walters' quantitative theorem -/

private lemma finite_intBox (ℓ R : ℕ) :
    Finite {u : Fin ℓ → ℤ // ∀ j, |u j| ≤ (R : ℤ)} := by
  let f : {u : Fin ℓ → ℤ // ∀ j, |u j| ≤ (R : ℤ)} →
      (Fin ℓ → Finset.Icc (-(R : ℤ)) (R : ℤ)) :=
    fun u j ↦ ⟨u.val j, Finset.mem_Icc.mpr (abs_le.mp (u.property j))⟩
  refine Finite.of_injective f ?_
  intro u v huv
  ext j
  exact congrArg Subtype.val (congrFun huv j)

private lemma abs_add_le_nat {x y : ℤ} {A B C : ℕ}
    (hx : |x| ≤ (A : ℤ)) (hy : |y| ≤ (B : ℤ)) (hC : A + B ≤ C) :
    |x + y| ≤ (C : ℤ) :=
  le_trans (abs_add_le x y) (by omega)

private lemma abs_add_sub_le_nat {x y z : ℤ} {A B C : ℕ}
    (hx : |x| ≤ (A : ℤ)) (hy : |y| ≤ (B : ℤ)) (hz : |z| ≤ (C : ℤ)) :
    |x + y - z| ≤ ((A + B + C : ℕ) : ℤ) :=
  le_trans (abs_sub (x + y) z) (le_trans (add_le_add_left (abs_add_le x y) _) (by omega))

private lemma fin_snoc_injective {α : Type*} {t : ℕ} {f : Fin t → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (Fin.snoc f x) := by
  intro k₁ k₂
  refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
  · intro _; rfl
  · intro i h
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h.symm (hx i)
  · intro i h
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h (hx i)
  · intro i₁ i₂ h
    simp only [Fin.snoc_castSucc] at h
    exact congrArg Fin.castSucc (hf h)

private lemma color_focusing_induction.{u} {ℓ : ℕ}
    {F : Finset (Fin ℓ → Polynomial ℤ)}
    (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    {q : Fin ℓ → Polynomial ℤ} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F, tupleNatDeg q ≤ tupleNatDeg p)
    {κ : Type u} [Finite κ]
    (hIH : ∀ (G : Finset (Fin ℓ → Polynomial ℤ)),
      Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) →
      (∀ g ∈ G, g ≠ 0 ∧ IsZeroConst g) →
      ∀ (κ' : Type u) [Finite κ'],
        ∃ B K : ℕ, 1 ≤ K ∧ ∀ C : (Fin ℓ → ℤ) → κ',
          ∃ (a : Fin ℓ → ℤ) (d : ℕ) (col : κ'),
            (∀ j, |a j| ≤ (B : ℤ)) ∧ 1 ≤ d ∧ d ≤ K ∧
            C a = col ∧ ∀ g ∈ G, C (a + evalTuple g d) = col)
    (t : ℕ) :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : (Fin ℓ → ℤ) → κ,
      (∃ (a : Fin ℓ → ℤ) (d : ℕ) (col : κ),
        (∀ j, |a j| ≤ (B : ℤ)) ∧ 1 ≤ d ∧ d ≤ K ∧
        c a = col ∧ ∀ p ∈ F, c (a + evalTuple p d) = col) ∨
      (∃ (a : Fin ℓ → ℤ) (s : Fin t → ℕ) (cols : Fin t → κ),
        (∀ j, |a j| ≤ (B : ℤ)) ∧ (∀ i, 1 ≤ s i ∧ s i ≤ K) ∧
        Function.Injective cols ∧
        ∀ i, ∀ p ∈ F, c (a + evalTuple p (s i)) = cols i) := by
  classical
  induction t with
  | zero =>
    refine ⟨0, 1, le_rfl, fun _ ↦ Or.inr ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩⟩
    · intro j; simp
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ t ih =>
    obtain ⟨B_t, K_t, hK_t, hFocus_t⟩ := ih
    let S_t : Finset ℤ := Finset.Icc 0 (K_t : ℤ)
    let R_t : ℕ :=
      (F ×ˢ S_t).sup (fun ps ↦ Finset.univ.sup (fun j ↦ ((ps.1 j).eval ps.2).natAbs))
    have hR_t : ∀ p ∈ F, ∀ z ∈ S_t, ∀ j, |(p j).eval z| ≤ (R_t : ℤ) := by
      intro p hp z hz j
      have h1 : ((p j).eval z).natAbs ≤ Finset.univ.sup (fun i ↦ ((p i).eval z).natAbs) :=
        Finset.le_sup (f := fun i ↦ ((p i).eval z).natAbs) (Finset.mem_univ j)
      have h2 : Finset.univ.sup (fun i ↦ ((p i).eval z).natAbs) ≤ R_t :=
        Finset.le_sup (f := fun ps : (Fin ℓ → Polynomial ℤ) × ℤ ↦
          Finset.univ.sup (fun i ↦ ((ps.1 i).eval ps.2).natAbs))
          (b := (p, z)) (Finset.mem_product.mpr ⟨hp, hz⟩)
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr (le_trans h1 h2)
    let G_t : Finset (Fin ℓ → Polynomial ℤ) :=
      ((F ×ˢ S_t).image (fun ps ↦ shiftSub q ps.1 ps.2)).erase 0
    have hG_wf : Multiset.IsDershowitzMannaLT (polyWeight G_t) (polyWeight F) :=
      polyWeight_shiftSub_lt hF hqF hq_min S_t
    have hG_zero : ∀ g ∈ G_t, g ≠ 0 ∧ IsZeroConst g := by
      intro g hg
      refine ⟨(Finset.mem_erase.mp hg).1, ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hg).2 with ⟨⟨p, s⟩, -, rfl⟩
      exact shiftSub_isZeroConst (hF q hqF).2 s
    let Box := {u : Fin ℓ → ℤ // ∀ j, |u j| ≤ ((B_t + R_t : ℕ) : ℤ)}
    have hBox_fin : Finite Box := finite_intBox ℓ (B_t + R_t)
    have hPal_fin : Finite (Box → κ) := Pi.finite
    obtain ⟨B_G, K_G, hK_G, hG_ramsey⟩ := hIH G_t hG_wf hG_zero (Box → κ)
    let Q_max : ℕ :=
      (Finset.Icc (1 : ℤ) (K_G : ℤ)).sup
        (fun y ↦ Finset.univ.sup (fun j ↦ ((q j).eval y).natAbs))
    have hQ_max : ∀ y : ℕ, 1 ≤ y → y ≤ K_G → ∀ j, |(q j).eval (y : ℤ)| ≤ (Q_max : ℤ) := by
      intro y hy1 hy2 j
      have hy_mem : (y : ℤ) ∈ Finset.Icc (1 : ℤ) (K_G : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : ((q j).eval (y : ℤ)).natAbs ≤ Q_max :=
        le_trans (Finset.le_sup (f := fun j ↦ ((q j).eval (y : ℤ)).natAbs) (Finset.mem_univ j))
          (Finset.le_sup (f := fun z : ℤ ↦
            Finset.univ.sup (fun j ↦ ((q j).eval z).natAbs)) hy_mem)
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hle
    refine ⟨B_G + B_t + Q_max, K_t + K_G, by omega, fun c ↦ ?_⟩
    let C : (Fin ℓ → ℤ) → (Box → κ) := fun x u ↦ c (x + u.val)
    obtain ⟨b, y, colC, hb, hy1, hy2, hCb, hCg⟩ := hG_ramsey C
    have hShiftEq : ∀ p ∈ F, ∀ z ∈ S_t, ∀ u : Box,
        c (b + evalTuple (shiftSub q p z) y + u.val) = c (b + u.val) := by
      intro p hp z hz u
      by_cases h0 : shiftSub q p z = 0
      · have hev : evalTuple (shiftSub q p z) y = 0 := by funext j; simp [evalTuple, h0]
        rw [hev, add_zero]
      · have hmem : shiftSub q p z ∈ G_t :=
          Finset.mem_erase.mpr
            ⟨h0, Finset.mem_image.mpr ⟨⟨p, z⟩, Finset.mem_product.mpr ⟨hp, hz⟩, rfl⟩⟩
        exact congrFun ((hCg _ hmem).trans hCb.symm) u
    rcases hFocus_t (fun x ↦ c (b + x)) with
      ⟨a', d, col, ha', hd1, hd2, hca', hcp⟩ |
      ⟨a', s, cols, ha', hs, hcols_inj, hcs⟩
    · refine Or.inl ⟨b + a', d, col,
        fun j ↦ abs_add_le_nat (hb j) (ha' j) (by omega), hd1, by omega, hca',
        fun p hp ↦ by simpa [add_assoc] using hcp p hp⟩
    · by_cases hhit : ∃ i : Fin t, cols i = c (b + a')
      · obtain ⟨i, hi⟩ := hhit
        refine Or.inl ⟨b + a', s i, c (b + a'),
          fun j ↦ abs_add_le_nat (hb j) (ha' j) (by omega),
          (hs i).1, by have := (hs i).2; omega, rfl,
          fun p hp ↦ by simpa [add_assoc, hi] using hcs i p hp⟩
      · push Not at hhit
        let a_new : Fin ℓ → ℤ := b + a' - evalTuple q y
        let s_new : Fin (t + 1) → ℕ := Fin.snoc (fun i ↦ y + s i) y
        let cols_new : Fin (t + 1) → κ := Fin.snoc cols (c (b + a'))
        refine Or.inr ⟨a_new, s_new, cols_new,
          fun j ↦ abs_add_sub_le_nat (hb j) (ha' j) (hQ_max y hy1 hy2 j),
          ?_, fin_snoc_injective hcols_inj hhit, ?_⟩
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simp only [s_new, Fin.snoc_last]; exact ⟨hy1, by omega⟩
          · intro i; simp only [s_new, Fin.snoc_castSucc]; have := hs i; exact ⟨by omega, by omega⟩
        · intro k p hp
          refine Fin.lastCases ?_ ?_ k
          · simp only [s_new, cols_new, Fin.snoc_last]
            have hu : ∀ j, |a' j| ≤ ((B_t + R_t : ℕ) : ℤ) := fun j ↦ by have := ha' j; omega
            have h0_mem : (0 : ℤ) ∈ S_t := Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg K_t⟩
            have hpt : a_new + evalTuple p y = b + evalTuple (shiftSub q p 0) y + a' := by
              funext j
              have hp0 : (p j).eval 0 = 0 := (hF p hp).2 j
              simp only [a_new, Pi.add_apply, Pi.sub_apply]
              rw [shiftSub_evalTuple]
              simp only [evalTuple, add_zero, hp0, sub_zero]
              omega
            rw [hpt]
            exact hShiftEq p hp 0 h0_mem ⟨a', hu⟩
          · intro i
            simp only [s_new, cols_new, Fin.snoc_castSucc]
            have hsi_mem : (s i : ℤ) ∈ S_t :=
              Finset.mem_Icc.mpr ⟨Int.natCast_nonneg (s i), Int.ofNat_le.mpr (hs i).2⟩
            have hu : ∀ j, |(a' + evalTuple p (s i)) j| ≤ ((B_t + R_t : ℕ) : ℤ) := fun j ↦
              abs_add_le_nat (ha' j) (hR_t p hp (s i : ℤ) hsi_mem j) le_rfl
            have hpt : a_new + evalTuple p (y + s i : ℕ) =
                b + evalTuple (shiftSub q p (s i)) y + (a' + evalTuple p (s i)) := by
              funext j
              simp only [a_new, Pi.add_apply, Pi.sub_apply]
              rw [shiftSub_evalTuple]
              simp only [evalTuple, Nat.cast_add]
              omega
            rw [hpt, hShiftEq p hp (s i) hsi_mem ⟨a' + evalTuple p (s i), hu⟩]
            exact hcs i p hp

private lemma exists_mono_poly_int_pi_nonzero.{u} {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ))
    (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    (κ : Type u) [Finite κ] :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : (Fin ℓ → ℤ) → κ,
      ∃ (a : Fin ℓ → ℤ) (d : ℕ) (col : κ),
        (∀ j, |a j| ≤ (B : ℤ)) ∧ 1 ≤ d ∧ d ≤ K ∧
        c a = col ∧ ∀ p ∈ F, c (a + evalTuple p d) = col := by
  classical
  let P : Multiset ℕ → Prop := fun w ↦
    ∀ (F : Finset (Fin ℓ → Polynomial ℤ)),
      polyWeight F = w → (∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p) →
      ∀ (κ' : Type u) [Finite κ'],
        ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : (Fin ℓ → ℤ) → κ',
          ∃ (a : Fin ℓ → ℤ) (d : ℕ) (col : κ'),
            (∀ j, |a j| ≤ (B : ℤ)) ∧ 1 ≤ d ∧ d ≤ K ∧
            c a = col ∧ ∀ p ∈ F, c (a + evalTuple p d) = col
  have hmain : ∀ w, P w := by
    intro w
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) w ?_
    intro w ih F rfl hF κ' _
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, 1, le_rfl, fun c ↦ ⟨0, 1, c 0, fun j ↦ by simp, le_rfl, le_rfl, rfl, ?_⟩⟩
      intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · obtain ⟨q, hqF, hq_min⟩ := Finset.exists_min_image F tupleNatDeg hne
      let instFintype : Fintype κ' := Fintype.ofFinite κ'
      obtain ⟨B, K, hK, hFocus⟩ :=
        color_focusing_induction (κ := κ') hF hqF hq_min
          (fun G hG_lt hG_zero κ'' _ ↦ ih (polyWeight G) hG_lt G rfl hG_zero κ'')
          (Fintype.card κ' + 1)
      refine ⟨B, K, hK, fun c ↦ ?_⟩
      rcases hFocus c with hWin | ⟨_, _, cols, _, _, hcols_inj, _⟩
      · exact hWin
      · have hle := Fintype.card_le_of_injective cols hcols_inj
        rw [Fintype.card_fin] at hle
        omega
  exact hmain (polyWeight F) F rfl hF κ

/-! ### 3. Public Bergelson--Leibman theorems and specializations -/

/-- **Multidimensional Bergelson--Leibman polynomial van der Waerden theorem on `Fin ℓ → ℤ`**:
for every finite color type `κ`, dimension `ℓ`, and finite family `F` of zero-constant integer
polynomial tuples `Fin ℓ → ℤ[X]`, there exist uniform bounds `B, K : ℕ` with `1 ≤ K` such that
every coloring `c : (Fin ℓ → ℤ) → κ` admits a basepoint `a : Fin ℓ → ℤ` with `|a j| ≤ B`, a step
`1 ≤ d ≤ K`, and a color `col : κ` such that `a` and all shifts `a + p(d)` (`p ∈ F`) have color
`col`. -/
theorem exists_mono_poly_int_pi {κ : Type*} [Finite κ] {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ j, (p j).eval 0 = 0) :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : (Fin ℓ → ℤ) → κ,
      ∃ (a : Fin ℓ → ℤ) (d : ℕ) (col : κ),
        (∀ j, |a j| ≤ (B : ℤ)) ∧ 1 ≤ d ∧ d ≤ K ∧
        c a = col ∧ ∀ p ∈ F, c (fun j ↦ a j + (p j).eval (d : ℤ)) = col := by
  classical
  have hF0 : ∀ p ∈ F.erase 0, p ≠ 0 ∧ IsZeroConst p := fun p hp ↦
    ⟨(Finset.mem_erase.mp hp).1, hF p (Finset.mem_erase.mp hp).2⟩
  obtain ⟨B, K, hK, hmono⟩ := exists_mono_poly_int_pi_nonzero (F.erase 0) hF0 κ
  refine ⟨B, K, hK, fun c ↦ ?_⟩
  obtain ⟨a, d, col, ha, hd1, hd2, hca, hcp⟩ := hmono c
  refine ⟨a, d, col, ha, hd1, hd2, hca, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    simpa using hca
  · exact hcp p (Finset.mem_erase.mpr ⟨hp0, hp⟩)

/-- **Quantitative polynomial van der Waerden theorem in additive commutative groups**:
for every finite color type `κ`, finite index type `ι`, and finite family `F` of zero-constant
integer polynomial tuples `ι → ℤ[X]`, there exist uniform bounds `B, K : ℕ` with `1 ≤ K` such that
for every additive commutative group `M`, basepoint `a₀ : M`, generators `v : ι → M`, and coloring
`c : M → κ`, there exist integer coordinates `u : ι → ℤ` with `|u i| ≤ B`, a step `1 ≤ d ≤ K`, and
a color `col : κ` making `a₀ + ∑ i, u i • v i` and all polynomial shifts
`a₀ + ∑ i, (u i + (p i).eval d) • v i` (`p ∈ F`) monochromatic of color `col`. -/
theorem exists_mono_poly_addCommGroup {κ ι : Type*} [Finite κ] [Fintype ι]
    (F : Finset (ι → Polynomial ℤ))
    (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0) :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ {M : Type*} [AddCommGroup M]
      (a₀ : M) (v : ι → M) (c : M → κ),
      ∃ (u : ι → ℤ) (d : ℕ) (col : κ),
        (∀ i, |u i| ≤ (B : ℤ)) ∧ 1 ≤ d ∧ d ≤ K ∧
        c (a₀ + ∑ i, u i • v i) = col ∧
        ∀ p ∈ F, c (a₀ + ∑ i, (u i + (p i).eval (d : ℤ)) • v i) = col := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let F' : Finset (Fin (Fintype.card ι) → Polynomial ℤ) := F.image (fun p ↦ p ∘ e.symm)
  have hF' : ∀ q ∈ F', ∀ j, (q j).eval 0 = 0 := by
    intro q hq j
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact hF p hp (e.symm j)
  obtain ⟨B, K, hK, hmono⟩ := exists_mono_poly_int_pi (κ := κ) F' hF'
  refine ⟨B, K, hK, fun {M} _ a₀ v c ↦ ?_⟩
  let c' : (Fin (Fintype.card ι) → ℤ) → κ := fun x ↦ c (a₀ + ∑ i, x (e i) • v i)
  obtain ⟨a, d, col, ha, hd1, hd2, hca, hcp⟩ := hmono c'
  refine ⟨fun i ↦ a (e i), d, col, fun i ↦ ha (e i), hd1, hd2, hca, fun p hp ↦ ?_⟩
  have hmem : p ∘ e.symm ∈ F' := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  simpa [c', Function.comp_apply, e.symm_apply_apply] using hcp (p ∘ e.symm) hmem

/-- **One-dimensional Bergelson--Leibman polynomial van der Waerden theorem on `ℤ`**:
for every finite color type `κ` and finite family `F` of zero-constant integer polynomials `ℤ[X]`,
there exist uniform bounds `B, K : ℕ` with `1 ≤ K` such that every coloring `c : ℤ → κ` admits
`a : ℤ` with `|a| ≤ B`, `1 ≤ d ≤ K`, and `col : κ` such that `c a = col` and
`c (a + p.eval d) = col` for all `p ∈ F`. -/
theorem exists_mono_poly_int {κ : Type*} [Finite κ]
    (F : Finset (Polynomial ℤ))
    (hF : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : ℤ → κ,
      ∃ (a : ℤ) (d : ℕ) (col : κ),
        |a| ≤ (B : ℤ) ∧ 1 ≤ d ∧ d ≤ K ∧
        c a = col ∧ ∀ p ∈ F, c (a + p.eval (d : ℤ)) = col := by
  classical
  let F' : Finset (Fin 1 → Polynomial ℤ) := F.image (fun p _ ↦ p)
  have hF' : ∀ q ∈ F', ∀ j : Fin 1, (q j).eval 0 = 0 := by
    intro q hq j
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact hF p hp
  obtain ⟨B, K, hK, hmono⟩ := exists_mono_poly_int_pi (κ := κ) F' hF'
  refine ⟨B, K, hK, fun c ↦ ?_⟩
  obtain ⟨a, d, col, ha, hd1, hd2, hca, hcp⟩ := hmono (fun x ↦ c (x 0))
  refine ⟨a 0, d, col, ha 0, hd1, hd2, hca, fun p hp ↦ ?_⟩
  exact hcp (fun _ ↦ p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

/-- **Quantitative polynomial van der Waerden theorem on `ℕ`**:
for every finite color type `κ` and finite family `F` of zero-constant natural-number polynomials
`ℕ[X]`, there exist uniform bounds `B, K : ℕ` with `1 ≤ K` such that every coloring `c : ℕ → κ`
admits `a ≤ B`, `1 ≤ d ≤ K`, and `col : κ` with `c a = col` and `c (a + p.eval d) = col` for all
`p ∈ F`. -/
theorem exists_mono_poly_nat {κ : Type*} [Finite κ]
    (F : Finset (Polynomial ℕ))
    (hF : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : ℕ → κ,
      ∃ (a d : ℕ) (col : κ),
        a ≤ B ∧ 1 ≤ d ∧ d ≤ K ∧
        c a = col ∧ ∀ p ∈ F, c (a + p.eval d) = col := by
  classical
  let F' : Finset (Polynomial ℤ) := F.image (Polynomial.map (Nat.castRingHom ℤ))
  have hmap_eval : ∀ (p : Polynomial ℕ) (n : ℕ),
      (p.map (Nat.castRingHom ℤ)).eval (n : ℤ) = ((p.eval n : ℕ) : ℤ) := fun p n ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  have hF' : ∀ q ∈ F', q.eval 0 = 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have h0 := hmap_eval p 0
    rw [Nat.cast_zero, hF p hp, Nat.cast_zero] at h0
    exact h0
  obtain ⟨B_Z, K, hK, hmono⟩ := exists_mono_poly_int (κ := κ) F' hF'
  refine ⟨2 * B_Z, K, hK, fun c ↦ ?_⟩
  obtain ⟨a_Z, d, col, ha_Z, hd1, hd2, hca, hcp⟩ := hmono (fun z ↦ c (z + (B_Z : ℤ)).toNat)
  have hnonneg : 0 ≤ a_Z + (B_Z : ℤ) := by
    have := (abs_le.mp ha_Z).1
    omega
  have hle_two : a_Z + (B_Z : ℤ) ≤ ((2 * B_Z : ℕ) : ℤ) := by
    have := (abs_le.mp ha_Z).2
    omega
  let a : ℕ := (a_Z + (B_Z : ℤ)).toNat
  have ha_cast : (a : ℤ) = a_Z + (B_Z : ℤ) := Int.toNat_of_nonneg hnonneg
  have ha_le : a ≤ 2 * B_Z := by omega
  refine ⟨a, d, col, ha_le, hd1, hd2, hca, fun p hp ↦ ?_⟩
  have hmem : p.map (Nat.castRingHom ℤ) ∈ F' := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hpt : (a_Z + (p.map (Nat.castRingHom ℤ)).eval (d : ℤ) + (B_Z : ℤ)).toNat = a + p.eval d := by
    rw [hmap_eval p d]
    have hsum : a_Z + ((p.eval d : ℕ) : ℤ) + (B_Z : ℤ) = ((a + p.eval d : ℕ) : ℤ) := by omega
    rw [hsum, Int.toNat_natCast]
  rw [← hpt]
  exact hcp (p.map (Nat.castRingHom ℤ)) hmem

private lemma poly_nat_eval_mono (p : Polynomial ℕ) {d K : ℕ} (h : d ≤ K) :
    p.eval d ≤ p.eval K := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- **Finitary polynomial van der Waerden theorem on `Fin N`**:
for every finite color type `κ` and finite family `F` of zero-constant natural-number polynomials
`ℕ[X]`, there exists `N ≥ 1` such that every coloring `c : Fin N → κ` admits `a < N`, `1 ≤ d`,
and `col : κ` with `c ⟨a, _⟩ = col` and `a + p.eval d < N`, `c ⟨a + p.eval d, _⟩ = col` for all
`p ∈ F`. -/
theorem exists_fin_mono_poly_nat {κ : Type*} [Finite κ]
    (F : Finset (Polynomial ℕ))
    (hF : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : Fin N → κ,
      ∃ (a d : ℕ) (col : κ) (ha : a < N),
        1 ≤ d ∧ c ⟨a, ha⟩ = col ∧
        ∀ p ∈ F, ∃ hp : a + p.eval d < N, c ⟨a + p.eval d, hp⟩ = col := by
  obtain ⟨B, K, hK, hmono⟩ := exists_mono_poly_nat (κ := κ) F hF
  let M : ℕ := F.sup (fun p ↦ p.eval K)
  let N : ℕ := B + M + 1
  refine ⟨N, by omega, fun c ↦ ?_⟩
  let col₀ : κ := c ⟨0, by omega⟩
  let c_ext : ℕ → κ := fun n ↦ if h : n < N then c ⟨n, h⟩ else col₀
  obtain ⟨a, d, col, haB, hd1, hdK, hca, hcp⟩ := hmono c_ext
  have haN : a < N := by omega
  refine ⟨a, d, col, haN, hd1, ?_, fun p hp ↦ ?_⟩
  · simpa [c_ext, haN] using hca
  · have hp_le : p.eval d ≤ M :=
      le_trans (poly_nat_eval_mono p hdK) (Finset.le_sup (f := fun q : Polynomial ℕ ↦ q.eval K) hp)
    have hpN : a + p.eval d < N := by omega
    refine ⟨hpN, ?_⟩
    simpa [c_ext, hpN] using hcp p hp

/-- **Degree-1 specialization recovering quantitative van der Waerden progressions on `ℕ`**:
for every finite color type `κ` and length `k : ℕ`, there exist uniform bounds `B, K : ℕ` with
`1 ≤ K` such that every coloring `c : ℕ → κ` admits `a ≤ B`, `1 ≤ d ≤ K`, and `col : κ` with
`c (a + i * d) = col` for all `i < k`. -/
theorem exists_mono_poly_linear_nat {κ : Type*} [Finite κ] (k : ℕ) :
    ∃ B K : ℕ, 1 ≤ K ∧ ∀ c : ℕ → κ,
      ∃ (a d : ℕ) (col : κ),
        a ≤ B ∧ 1 ≤ d ∧ d ≤ K ∧
        ∀ i < k, c (a + i * d) = col := by
  classical
  let F : Finset (Polynomial ℕ) := (Finset.range k).image (fun i ↦ Polynomial.C i * Polynomial.X)
  have hF : ∀ p ∈ F, p.eval 0 = 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩
    simp
  obtain ⟨B, K, hK, hmono⟩ := exists_mono_poly_nat (κ := κ) F hF
  refine ⟨B, K, hK, fun c ↦ ?_⟩
  obtain ⟨a, d, col, ha, hd1, hd2, _, hcp⟩ := hmono c
  refine ⟨a, d, col, ha, hd1, hd2, fun i hi ↦ ?_⟩
  have hmem : Polynomial.C i * Polynomial.X ∈ F :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  simpa using hcp (Polynomial.C i * Polynomial.X) hmem

/-! ### 4. Sharpness counterexamples and concrete square-shift witness -/

/-- **Sharpness of the zero-constant-term hypothesis**: for the constant polynomial `p(X) = 1`
(which has `p.eval 0 = 1 ≠ 0`), the alternating parity coloring `ℕ → Fin 2` admits no
monochromatic pair `{a, a + p.eval d}`. -/
theorem not_exists_mono_poly_const_one :
    ∃ c : ℕ → Fin 2, ∀ (a d : ℕ) (col : Fin 2),
      c a = col → c (a + (Polynomial.C 1 : Polynomial ℕ).eval d) ≠ col := by
  refine ⟨fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩, fun a d col hca hcb ↦ ?_⟩
  simp only [Polynomial.eval_C] at hcb
  have heq : a % 2 = (a + 1) % 2 := congrArg Fin.val (hca.trans hcb.symm)
  omega

/-- **Sharpness of the finite-palette hypothesis**: for the identity coloring `id : ℕ → ℕ` and
`p(X) = X`, there is no monochromatic pair `{a, a + p.eval d}` with `1 ≤ d`. -/
theorem not_exists_mono_poly_infinite_palette :
    ∃ c : ℕ → ℕ, ∀ (a d col : ℕ),
      1 ≤ d → c a = col → c (a + (Polynomial.X : Polynomial ℕ).eval d) ≠ col := by
  refine ⟨id, fun a d col hd hca hcb ↦ ?_⟩
  simp only [id_eq, Polynomial.eval_X] at hca hcb
  omega

/-- **Concrete two-color square-shift witness**: every two-coloring `c : ℕ → Fin 2` contains a
monochromatic pair `{a, a + d ^ 2}` (corresponding to `p(X) = X ^ 2`) with `a ≤ 3` and
`1 ≤ d ≤ 2`. -/
theorem exists_mono_square_shift_nat (c : ℕ → Fin 2) :
    ∃ (a d : ℕ) (col : Fin 2),
      a ≤ 3 ∧ 1 ≤ d ∧ d ≤ 2 ∧ c a = col ∧ c (a + d ^ 2) = col := by
  by_cases h01 : c 0 = c 1
  · exact ⟨0, 1, c 0, by omega, le_rfl, by omega, rfl, h01.symm⟩
  · by_cases h12 : c 1 = c 2
    · exact ⟨1, 1, c 1, by omega, le_rfl, by omega, rfl, h12.symm⟩
    · by_cases h23 : c 2 = c 3
      · exact ⟨2, 1, c 2, by omega, le_rfl, by omega, rfl, h23.symm⟩
      · by_cases h34 : c 3 = c 4
        · exact ⟨3, 1, c 3, by omega, le_rfl, by omega, rfl, h34.symm⟩
        · have h04 : c 0 = c 4 := by
            have h0 := (c 0).isLt
            have h1 := (c 1).isLt
            have h2 := (c 2).isLt
            have h3 := (c 3).isLt
            have h4 := (c 4).isLt
            have hn01 : (c 0).val ≠ (c 1).val := fun h ↦ h01 (Fin.ext h)
            have hn12 : (c 1).val ≠ (c 2).val := fun h ↦ h12 (Fin.ext h)
            have hn23 : (c 2).val ≠ (c 3).val := fun h ↦ h23 (Fin.ext h)
            have hn34 : (c 3).val ≠ (c 4).val := fun h ↦ h34 (Fin.ext h)
            exact Fin.ext (by omega)
          exact ⟨0, 2, c 0, by omega, by omega, le_rfl, rfl, h04.symm⟩

end Combinatorics

end
