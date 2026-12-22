module

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Coprime Reduction, Sign Alternation, Wronskian Positivity, and Obreschkoff's Theorem

Develops coprime reduction, root sign-alternation criteria, polynomial Wronskian positivity,
positive-cone interlacing, and Obreschkoff's theorem characterizing interlacing via real-rooted
linear combinations.

## Main declarations

- Coprime reduction (`exists_isCoprime_factor_of_isPosLeadRealRooted`) and sign alternation
  (`eval_sortedRootsDesc_sign_nonneg_of_brandenInterlaces`,
  `eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime`,
  `eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime`,
  `eval_derivative_sortedRootsDesc_sign_pos`, `brandenInterlaces_of_eval_sortedRootsDesc_sign`,
  `brandenInterlaces_right_of_eval_sortedRootsDesc_sign`,
  `brandenInterlaces_of_eval_sortedRootsDesc_sign_nonneg`)
- Interlacing polynomial Wronskian (`interlacingWronskian`,
  `interlacingWronskian_eq_wronskian_swap`, `interlacingWronskian_eq_neg_wronskian`,
  `interlacingWronskian_eq_sum_sq_of_nodup`,
  `interlacingWronskian_eval_pos_of_brandenInterlaces_of_isCoprime`,
  `interlacingWronskian_eval_nonneg_of_brandenInterlaces`,
  `brandenInterlaces_of_interlacingWronskian_eval_nonneg`)
- Positive-cone interlacing (`brandenInterlaces_linearCombination_of_nonneg`) and Obreschkoff's
  theorem (`splits_linearCombination_iff_brandenInterlaces_or`,
  `splits_linearCombination_iff_hasInterlacingRoots_or`)

## References

* Aurelien Gribinski, *A notion of entropy on the roots of polynomials*, arXiv:1907.12826 (2019)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Coprime reduction, sign alternation, and Wronskian positivity -/

section SignAlternationAndWronskian

private lemma card_fin_filter_lt {L k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter fun j : Fin L ↦ j.val < k).card = k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, show (Finset.univ.filter
      fun j : Fin L ↦ j.val < k).image Fin.val = Finset.range k by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩,
    Finset.card_range]

private lemma card_filter_roots_eq_finset_card (f : ℝ[X]) (p : ℝ → Prop) [DecidablePred p] :
    (f.roots.filter p).card = (Finset.univ.filter fun j : Fin f.sortedRootsDesc.length ↦
      p f.sortedRootsDesc[j.val]).card := by
  set S : Finset (Fin f.sortedRootsDesc.length) :=
    Finset.univ.filter fun j ↦ p f.sortedRootsDesc[j.val]
  rw [show (f.roots.filter p).card = (f.sortedRootsDesc.filter fun x ↦ decide (p x)).length by
      rw [← coe_sortedRootsDesc f, Multiset.filter_coe, Multiset.coe_card]]
  have hmap : f.sortedRootsDesc = (List.finRange f.sortedRootsDesc.length).map
      fun j ↦ f.sortedRootsDesc[j.val] := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  conv_lhs => rw [hmap, List.filter_map, List.length_map]
  rw [← Finset.length_toList S]
  exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (Finset.nodup_toList S)).mpr fun j ↦ by simp [S]).length_eq

private lemma not_common_root_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) (r : ℝ)
    (hf : f.eval r = 0) (hg : g.eval r = 0) : False := by
  rcases hcop with ⟨u, v, huv⟩
  have h1 := congrArg (fun p : ℝ[X] ↦ p.eval r) huv; simp [hf, hg] at h1


private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_mul_succ (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, neg_one_pow_mul_self, one_mul]

private lemma leadingCoeff_pos_of_monic_mul {d p q : ℝ[X]} (hd : d.Monic)
    (heq : p = d * q) (hp : 0 < p.leadingCoeff) : 0 < q.leadingCoeff := by
  rwa [heq, leadingCoeff_mul, hd.leadingCoeff, one_mul] at hp

/-- Factoring out the monic greatest common divisor `d = normalize (EuclideanDomain.gcd f g)` of
two positive-leading real-rooted polynomials yields coprime positive-leading real-rooted
quotients `f₀, g₀` with `f = d * f₀` and `g = d * g₀`. -/
theorem exists_isCoprime_factor_of_isPosLeadRealRooted {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) :
    ∃ d f₀ g₀ : ℝ[X],
      d.IsPosLeadRealRooted ∧ f₀.IsPosLeadRealRooted ∧ g₀.IsPosLeadRealRooted ∧
      IsCoprime f₀ g₀ ∧ f = d * f₀ ∧ g = d * g₀ := by
  classical
  let raw := EuclideanDomain.gcd f g; let d := normalize raw
  have hd_monic : d.Monic := monic_normalize fun h0 ↦
    hf.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g))
  rcases normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left f g) with ⟨f₀, hf₀_eq⟩
  rcases normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right f g) with ⟨g₀, hg₀_eq⟩
  have hd_pos : d.IsPosLeadRealRooted :=
    isPosLeadRealRooted_of_dvd hf ⟨f₀, hf₀_eq⟩ (hd_monic.leadingCoeff ▸ zero_lt_one)
  refine ⟨d, f₀, g₀, hd_pos,
    isPosLeadRealRooted_of_dvd hf ⟨d, by rw [hf₀_eq, mul_comm]⟩
      (leadingCoeff_pos_of_monic_mul hd_monic hf₀_eq hf.leadingCoeff_pos),
    isPosLeadRealRooted_of_dvd hg ⟨d, by rw [hg₀_eq, mul_comm]⟩
      (leadingCoeff_pos_of_monic_mul hd_monic hg₀_eq hg.leadingCoeff_pos),
    ⟨EuclideanDomain.gcdA f g * (normUnit raw : ℝ[X]),
     EuclideanDomain.gcdB f g * (normUnit raw : ℝ[X]), mul_left_cancel₀ hd_pos.ne_zero <| by
      have h1 : d * (EuclideanDomain.gcdA f g * (normUnit raw : ℝ[X]) * f₀ +
          EuclideanDomain.gcdB f g * (normUnit raw : ℝ[X]) * g₀) =
          (d * f₀ * EuclideanDomain.gcdA f g + d * g₀ * EuclideanDomain.gcdB f g) *
            (normUnit raw : ℝ[X]) := by ring
      rw [h1, ← hf₀_eq, ← hg₀_eq, ← EuclideanDomain.gcd_eq_gcd_ab f g, mul_one]; rfl⟩,
    hf₀_eq, hg₀_eq⟩

private lemma prod_fin_ite_neg_one {L k : ℕ} (hk : k ≤ L) :
    (∏ i : Fin L, if i.val < k then (-1 : ℝ) else 1) = (-1 : ℝ) ^ k := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_fin_filter_lt hk]

private lemma list_prod_map_eq_fin_prod {α : Type*} [CommMonoid α] (l : List ℝ)
    (φ : ℝ → α) : (l.map φ).prod = ∏ i : Fin l.length, φ l[i.val] := by
  rw [← List.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma sign_mul_eval_nonneg_of_split {f : ℝ[X]} (hf : f.IsPosLeadRealRooted)
    {x : ℝ} {k : ℕ} (hk : k ≤ f.sortedRootsDesc.length)
    (hgt : ∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length), i < k → x ≤ f.sortedRootsDesc[i])
    (hlt : ∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length),
      k ≤ i → f.sortedRootsDesc[i] ≤ x) : 0 ≤ (-1 : ℝ) ^ k * f.eval x := by
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hf.splits x,
    list_prod_map_eq_fin_prod, ← prod_fin_ite_neg_one hk,
    show (∏ i : Fin f.sortedRootsDesc.length, if i.val < k then (-1 : ℝ) else 1) *
        (f.leadingCoeff * ∏ i : Fin f.sortedRootsDesc.length, (x - f.sortedRootsDesc[i.val])) =
      f.leadingCoeff * ∏ i : Fin f.sortedRootsDesc.length,
        ((if i.val < k then (-1 : ℝ) else 1) * (x - f.sortedRootsDesc[i.val])) by
      rw [Finset.prod_mul_distrib]; ring]
  refine mul_nonneg hf.leadingCoeff_pos.le (Finset.prod_nonneg fun i _ ↦ ?_)
  split_ifs with hi
  · linarith [hgt i.val i.isLt hi]
  · linarith [hlt i.val i.isLt (Nat.le_of_not_lt hi)]

/-- If `f ≪ g` for positive-leading real-rooted `f, g`, then `(-1)^k * f(b_k) ≥ 0` at every
descending root `b_k` of `g`. -/
theorem eval_sortedRootsDesc_sign_nonneg_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {k : ℕ} (hk : k < g.sortedRootsDesc.length) :
    0 ≤ (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k] := by
  have hint := h.hasInterlacingRoots hf.ne_zero hg.ne_zero; have hlen := hint.1
  refine sign_mul_eval_nonneg_of_split hf (by omega)
    (fun i hi hik ↦
      (sortedRootsDesc_antitone (by omega) hk (by omega)).trans (hint.2.2 i hi (by omega)))
    (fun i hi hki ↦ (hint.2.1 i hi (by omega)).trans (sortedRootsDesc_antitone hk (by omega) hki))

/-- If `f ≪ g` for coprime positive-leading real-rooted `f, g`, then `(-1)^k * f(b_k) > 0` at
every descending root `b_k` of `g`. -/
theorem eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hcop : IsCoprime f g)
    (h : f.BrandenInterlaces g) {k : ℕ} (hk : k < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k] :=
  lt_of_le_of_ne (eval_sortedRootsDesc_sign_nonneg_of_brandenInterlaces hf hg h hk) fun heq ↦
    not_common_root_of_isCoprime hcop g.sortedRootsDesc[k]
      ((mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero k (by norm_num)))
      ((mem_roots hg.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk)))

/-- If `f ≪ g` for coprime positive-leading real-rooted `f, g`, then `(-1)^(k+1) * g(a_k) > 0`
at every descending root `a_k` of `f`. -/
theorem eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hcop : IsCoprime f g)
    (h : f.BrandenInterlaces g) {k : ℕ} (hk : k < f.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ (k + 1) * g.eval f.sortedRootsDesc[k] := by
  have hint := h.hasInterlacingRoots hf.ne_zero hg.ne_zero; have hlen := hint.1
  have hnn : 0 ≤ (-1 : ℝ) ^ (k + 1) * g.eval f.sortedRootsDesc[k] :=
    sign_mul_eval_nonneg_of_split hg (by omega)
      (fun i hi hik ↦
        (sortedRootsDesc_antitone (by omega) hk (by omega)).trans (hint.2.1 i (by omega) hi))
      (fun i hi hki ↦
        (sortedRootsDesc_antitone (by omega) hi hki).trans (hint.2.2 k hk (by omega)))
  exact lt_of_le_of_ne hnn fun heq ↦ not_common_root_of_isCoprime hcop f.sortedRootsDesc[k]
    ((mem_roots hf.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk)))
    ((mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero (k + 1) (by norm_num)))

private lemma eq_X_sub_C_mul_prod_erase {g : ℝ[X]} (hg : g.Splits)
    (i : Fin g.sortedRootsDesc.length) :
    g = (X - C g.sortedRootsDesc[i.val]) *
      (C g.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C g.sortedRootsDesc[j.val])) := by
  have hprod : g = C g.leadingCoeff *
      ∏ j : Fin g.sortedRootsDesc.length, (X - C g.sortedRootsDesc[j.val]) := by
    conv_lhs => rw [hg.eq_prod_roots, ← coe_sortedRootsDesc g]
    simp only [Multiset.map_coe, Multiset.prod_coe, list_prod_map_eq_fin_prod]
  conv_lhs => rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

private lemma eval_derivative_sortedRootsDesc {g : ℝ[X]} (hg : g.Splits)
    (i : Fin g.sortedRootsDesc.length) :
    g.derivative.eval g.sortedRootsDesc[i.val] =
      g.leadingCoeff *
        ∏ j ∈ Finset.univ.erase i, (g.sortedRootsDesc[i.val] - g.sortedRootsDesc[j.val]) := by
  have hd := congrArg derivative (eq_X_sub_C_mul_prod_erase hg i)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
  simp [hd, eval_prod]

/-- At the `k`-th descending simple root `b_k` of a positive-leading real-rooted polynomial `g`,
the derivative satisfies `(-1)^k * g'(b_k) > 0`. -/
theorem eval_derivative_sortedRootsDesc_sign_pos {g : ℝ[X]} (hg : g.IsPosLeadRealRooted)
    (hnd : g.roots.Nodup) {k : ℕ} (hk : k < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ k * g.derivative.eval g.sortedRootsDesc[k] := by
  set idx : Fin g.sortedRootsDesc.length := ⟨k, hk⟩
  rw [eval_derivative_sortedRootsDesc hg.splits idx]
  have hpow : (-1 : ℝ) ^ k =
      ∏ j ∈ Finset.univ.erase idx, if j.val < k then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show (Finset.univ.erase idx).filter (fun j ↦ j.val < k) =
        Finset.univ.filter fun j : Fin g.sortedRootsDesc.length ↦ j.val < k by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨And.right, fun h ↦ ⟨fun heq ↦ by subst heq; exact lt_irrefl _ h, h⟩⟩,
      card_fin_filter_lt hk.le]
  rw [show (-1 : ℝ) ^ k * (g.leadingCoeff * ∏ j ∈ Finset.univ.erase idx,
        (g.sortedRootsDesc[idx.val] - g.sortedRootsDesc[j.val])) =
      g.leadingCoeff * ∏ j ∈ Finset.univ.erase idx,
        ((if j.val < k then (-1 : ℝ) else 1) *
          (g.sortedRootsDesc[idx.val] - g.sortedRootsDesc[j.val])) by
      rw [hpow, Finset.prod_mul_distrib]; ring]
  refine mul_pos hg.leadingCoeff_pos (Finset.prod_pos fun j hj ↦ ?_)
  have hne : j.val ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  split_ifs with hlt
  · linarith [sortedRootsDesc_strictAnti_of_nodup hnd j.isLt hk hlt]
  · linarith [sortedRootsDesc_strictAnti_of_nodup hnd hk j.isLt (by omega)]

private lemma le_roots_of_strictAnti_roots {f : ℝ[X]} (hf0 : f ≠ 0) {rs : List ℝ}
    (hanti : rs.Pairwise (· > ·)) (hroots : ∀ r ∈ rs, f.eval r = 0) :
    (rs : Multiset ℝ) ≤ f.roots := by
  have hnd : rs.Nodup := hanti.imp fun h ↦ ne_of_gt h
  refine Multiset.le_iff_count.mpr fun r ↦ ?_
  by_cases hr : r ∈ rs
  · have : Multiset.count r (rs : Multiset ℝ) = 1 := by
      rw [Multiset.coe_count, List.Nodup.count hnd, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
    have := Multiset.one_le_count_iff_mem.mpr ((mem_roots hf0).mpr (hroots r hr)); omega
  · rw [Multiset.coe_count, List.count_eq_zero.mpr hr]; exact Nat.zero_le _

private lemma eq_of_list_strictAnti_roots {f : ℝ[X]} (hf0 : f ≠ 0) {rs : List ℝ}
    (hanti : rs.Pairwise (· > ·)) (hroots : ∀ r ∈ rs, f.eval r = 0)
    (hlen : rs.length = f.natDegree) : f.Splits ∧ f.sortedRootsDesc = rs := by
  have hle := le_roots_of_strictAnti_roots hf0 hanti hroots
  have hcard : f.roots.card = f.natDegree := le_antisymm (card_roots' f)
    (by have := Multiset.card_le_card hle; rw [Multiset.coe_card, hlen] at this; exact this)
  have hperm : f.sortedRootsDesc.Perm rs := by
    rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc,
      Multiset.eq_of_le_of_card_le hle (by rw [Multiset.coe_card, hlen, hcard])]
  exact ⟨splits_iff_card_roots.mpr hcard,
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (pairwise_ge_sortedRootsDesc f) (hanti.imp fun h ↦ le_of_lt h)⟩

private lemma exists_root_Ioo_of_mul_neg {f : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : f.eval u * f.eval v < 0) : ∃ r, u < r ∧ r < v ∧ f.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · rcases intermediate_value_Ioo huv.le f.continuous.continuousOn ⟨hu, by nlinarith⟩ with
      ⟨r, ⟨hr1, hr2⟩, hfr⟩; exact ⟨r, hr1, hr2, hfr⟩
  · rcases intermediate_value_Ioo' huv.le f.continuous.continuousOn ⟨by nlinarith, hu⟩ with
      ⟨r, ⟨hr1, hr2⟩, hfr⟩; exact ⟨r, hr1, hr2, hfr⟩

private lemma exists_eval_pos_of_gt {f : ℝ[X]} (hlead : 0 < f.leadingCoeff) (B : ℝ) :
    ∃ x > B, 0 < f.eval x := by
  by_cases hdeg : f.natDegree = 0
  · exact ⟨B + 1, by linarith, by
      rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]; simpa [leadingCoeff, hdeg] using hlead⟩
  · rcases (((f.tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)) hlead.le).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))).and
      (Filter.eventually_gt_atTop B)).exists with ⟨x, hfx, hxB⟩
    exact ⟨x, hxB, hfx⟩

private lemma exists_sign_mul_eval_pos_of_lt {f : ℝ[X]} (hlead : 0 < f.leadingCoeff) (B : ℝ) :
    ∃ x < B, 0 < (-1 : ℝ) ^ f.natDegree * f.eval x := by
  set p : ℝ[X] := C ((-1 : ℝ) ^ f.natDegree) * f.comp (-X)
  have hp_lead : 0 < p.leadingCoeff := by
    have hcomp : (f.comp (-X)).leadingCoeff = (-1 : ℝ) ^ f.natDegree * f.leadingCoeff := by
      rw [leadingCoeff_comp (by simp), leadingCoeff_neg, leadingCoeff_X]; ring
    rwa [leadingCoeff_mul, leadingCoeff_C, hcomp, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  rcases exists_eval_pos_of_gt hp_lead (-B) with ⟨t, ht, hpt⟩
  exact ⟨-t, by linarith, by simpa [p, eval_mul, eval_C, eval_comp, eval_neg, eval_X] using hpt⟩

private lemma exists_strictAnti_mid_roots {f g : ℝ[X]} (hnd : g.roots.Nodup)
    (hsign : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k]) :
    ∃ rs : List ℝ, rs.length = g.sortedRootsDesc.length - 1 ∧ rs.Pairwise (· > ·) ∧
      (∀ r ∈ rs, f.eval r = 0) ∧
      (∀ (i : ℕ) (hi : i < rs.length) (hi' : i + 1 < g.sortedRootsDesc.length),
        g.sortedRootsDesc[i + 1] < rs[i] ∧ rs[i] < g.sortedRootsDesc[i]) := by
  have hmid : ∀ (k : ℕ) (hk : k + 1 < g.sortedRootsDesc.length),
      ∃ r, g.sortedRootsDesc[k + 1] < r ∧ r < g.sortedRootsDesc[k] ∧ f.eval r = 0 :=
    fun k hk ↦ exists_root_Ioo_of_mul_neg
      (sortedRootsDesc_strictAnti_of_nodup hnd (by omega) hk (Nat.lt_succ_self k))
      (by have := mul_pos (hsign k (by omega)) (hsign (k + 1) hk)
          have := neg_one_pow_mul_succ k; nlinarith)
  choose rmid hgt hlt hzero using hmid
  let rs := List.ofFn fun i : Fin (g.sortedRootsDesc.length - 1) ↦ rmid i.val (by omega)
  refine ⟨rs, List.length_ofFn, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_,
    fun r hr ↦ by rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact hzero i.val (by omega),
    fun i hi hi' ↦ by simp only [rs, List.getElem_ofFn]; exact ⟨hgt i hi', hlt i hi'⟩⟩
  simp only [rs, List.length_ofFn] at hi hj; simp only [rs, List.getElem_ofFn]
  exact lt_trans (hlt j (by omega))
    (lt_of_le_of_lt (sortedRootsDesc_antitone (by omega) (by omega) (by omega)) (hgt i (by omega)))

/-- Sign-alternation criterion for `f ≪ g`: if `g` is positive-leading real-rooted with simple
roots `b_0 > ⋯ > b_{n-1}`, `f` has positive leading coefficient with
`deg g ∈ {deg f, deg f + 1}`, and `(-1)^k * f(b_k) > 0` for all `k < n`, then `f` is
positive-leading real-rooted and `f ≪ g`. -/
theorem brandenInterlaces_of_eval_sortedRootsDesc_sign {f g : ℝ[X]}
    (hg : g.IsPosLeadRealRooted) (hnd : g.roots.Nodup) (hlead : 0 < f.leadingCoeff)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1)
    (hsign : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k]) :
    f.IsPosLeadRealRooted ∧ f.BrandenInterlaces g := by
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hlead.ne'
  have hblen := length_sortedRootsDesc_of_splits hg.splits
  rcases exists_strictAnti_mid_roots hnd hsign with ⟨rm, hrm_len, hrm_anti, hrm_roots, hrm_bd⟩
  rcases hdeg with heq | hsucc
  · rcases Nat.eq_zero_or_pos g.sortedRootsDesc.length with hb0 | hbpos
    · have hfpos : f.IsPosLeadRealRooted := ⟨Splits.of_natDegree_eq_zero (by omega), hlead⟩
      have := length_sortedRootsDesc_of_splits hfpos.splits
      exact ⟨hfpos, Or.inr (Or.inr ⟨hfpos, hg, Or.inl (by omega),
        fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩)⟩
    · set m := g.sortedRootsDesc.length - 1
      rcases exists_sign_mul_eval_pos_of_lt hlead g.sortedRootsDesc[m] with ⟨M, hM_lt, hM_sign⟩
      have hneg_last : f.eval M * f.eval g.sortedRootsDesc[m] < 0 := by
        have := mul_pos (hsign m (by omega)) hM_sign
        have : (-1 : ℝ) ^ m * (-1 : ℝ) ^ f.natDegree = -1 := by
          rw [show f.natDegree = m + 1 by omega]; exact neg_one_pow_mul_succ m
        nlinarith
      rcases exists_root_Ioo_of_mul_neg hM_lt hneg_last with ⟨rlast, _, hrlast_lt, hrlast_zero⟩
      let rs : List ℝ := rm ++ [rlast]
      have hrs_len : rs.length = g.sortedRootsDesc.length := by
        simp only [rs, List.length_append, List.length_singleton, hrm_len]; omega
      have hanti : rs.Pairwise (· > ·) := List.pairwise_append.mpr
        ⟨hrm_anti, List.pairwise_singleton _ _, fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hy]; rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
          exact lt_trans hrlast_lt (lt_of_le_of_lt
            (sortedRootsDesc_antitone (by omega) (by omega) (by omega))
            (hrm_bd i hi (by omega)).1)⟩
      have hroots : ∀ r ∈ rs, f.eval r = 0 := fun r hr ↦ (List.mem_append.mp hr).elim
        (hrm_roots r) fun h2 ↦ (List.mem_singleton.mp h2) ▸ hrlast_zero
      rcases eq_of_list_strictAnti_roots hf0 hanti hroots (by omega) with ⟨hsplits, hsort⟩
      refine ⟨⟨hsplits, hlead⟩, Or.inr (Or.inr ⟨⟨hsplits, hlead⟩, hg,
        Or.inl (by rw [hsort, hrs_len]), fun i _ hi' ↦ ?_, fun i _ hi' ↦ ?_⟩)⟩
      · simp only [hsort, rs]
        by_cases hlt : i < rm.length
        · rw [List.getElem_append_left hlt]; exact (hrm_bd i hlt (by omega)).2.le
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          simpa [show i = m by omega] using hrlast_lt.le
      · simp only [hsort, rs]; rw [List.getElem_append_left (by omega)]
        exact (hrm_bd i (by omega) hi').1.le
  · rcases eq_of_list_strictAnti_roots hf0 hrm_anti hrm_roots (by omega) with ⟨hsplits, hsort⟩
    refine ⟨⟨hsplits, hlead⟩, Or.inr (Or.inr ⟨⟨hsplits, hlead⟩, hg,
      Or.inr (by rw [hsort, hrm_len]; omega),
      fun i hi _ ↦ by
        simp only [hsort]
        exact (hrm_bd i (hsort ▸ hi) (by rw [hsort, hrm_len] at hi; omega)).2.le,
      fun i hi hi' ↦ by simp only [hsort]; exact (hrm_bd i (hsort ▸ hi) hi').1.le⟩)⟩

/-- Dual sign-alternation criterion for `g ≪ f`: if `g` is positive-leading real-rooted with
simple roots `b_0 > ⋯ > b_{n-1}`, `f` has positive leading coefficient with
`deg f ∈ {deg g, deg g + 1}`, and `(-1)^(k+1) * f(b_k) > 0` for all `k < n`, then `f` is
positive-leading real-rooted and `g ≪ f`. -/
theorem brandenInterlaces_right_of_eval_sortedRootsDesc_sign {f g : ℝ[X]}
    (hg : g.IsPosLeadRealRooted) (hnd : g.roots.Nodup) (hlead : 0 < f.leadingCoeff)
    (hdeg : f.natDegree = g.natDegree ∨ f.natDegree = g.natDegree + 1)
    (hsign : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (k + 1) * f.eval g.sortedRootsDesc[k]) :
    f.IsPosLeadRealRooted ∧ g.BrandenInterlaces f := by
  let B : ℝ := if h : 0 < g.sortedRootsDesc.length then g.sortedRootsDesc[0] else 0
  rcases exists_eval_pos_of_gt hlead B with ⟨U, hU_gt, hU_pos⟩
  have hU_gt_all : ∀ r ∈ g.roots, r < U := fun r hr ↦ by
    rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr) with ⟨i, hi, rfl⟩
    have h0 : 0 < g.sortedRootsDesc.length := by omega
    exact lt_of_le_of_lt (sortedRootsDesc_antitone h0 hi (Nat.zero_le i))
      (by simpa only [B, h0, ↓reduceDIte] using hU_gt)
  have hg₁_pos := isPosLeadRealRooted_mul (isPosLeadRealRooted_X_sub_C U) hg
  have hg₁_roots : ((X - C U) * g).roots = U ::ₘ g.roots := by
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero U) hg.ne_zero), roots_X_sub_C,
      Multiset.singleton_add]
  have hg₁_nd : ((X - C U) * g).roots.Nodup :=
    hg₁_roots ▸ Multiset.nodup_cons.mpr ⟨fun hU ↦ lt_irrefl U (hU_gt_all U hU), hnd⟩
  have hg₁_sort : ((X - C U) * g).sortedRootsDesc = U :: g.sortedRootsDesc := by
    rw [sortedRootsDesc_def, sortedRootsDesc_def, hg₁_roots,
      Multiset.sort_cons U g.roots (· ≥ ·) fun r hr ↦ (hU_gt_all r hr).le]
  have hg₁_deg : ((X - C U) * g).natDegree = g.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero U) hg.ne_zero, natDegree_X_sub_C, add_comm]
  have hsign₁ : ∀ (k : ℕ) (hk : k < ((X - C U) * g).sortedRootsDesc.length),
      (0 : ℝ) < (-1 : ℝ) ^ k * f.eval ((X - C U) * g).sortedRootsDesc[k] := fun k hk ↦ by
    cases k with
    | zero => simp [hg₁_sort, hU_pos]
    | succ j =>
      have hj : j < g.sortedRootsDesc.length := by rw [hg₁_sort, List.length_cons] at hk; omega
      simpa only [hg₁_sort, List.getElem_cons_succ] using hsign j hj
  rcases brandenInterlaces_of_eval_sortedRootsDesc_sign hg₁_pos hg₁_nd hlead
      (by rw [hg₁_deg]; omega) hsign₁ with ⟨hf_pos, hf_int⟩
  have hint := hf_int.hasInterlacingRoots hf_pos.ne_zero hg₁_pos.ne_zero
  have := length_sortedRootsDesc_of_splits hf_pos.splits
  have := length_sortedRootsDesc_of_splits hg.splits
  refine ⟨hf_pos, Or.inr (Or.inr ⟨hg, hf_pos, by omega,
    fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩)⟩
  · simpa only [hg₁_sort, List.getElem_cons_succ] using
      hint.2.2 i hi' (by rw [hg₁_sort, List.length_cons]; omega)
  · simpa only [hg₁_sort, List.getElem_cons_succ] using
      hint.2.1 (i + 1) hi' (by rw [hg₁_sort, List.length_cons]; omega)

private lemma index_eq_card_filter_gt_of_nodup {g : ℝ[X]} (hnd : g.roots.Nodup) {k : ℕ}
    (hk : k < g.sortedRootsDesc.length) :
    k = (g.roots.filter fun x ↦ g.sortedRootsDesc[k] < x).card := by
  rw [card_filter_roots_eq_finset_card, show (Finset.univ.filter
      fun j : Fin g.sortedRootsDesc.length ↦ g.sortedRootsDesc[k] < g.sortedRootsDesc[j.val]) =
      Finset.univ.filter fun j : Fin g.sortedRootsDesc.length ↦ j.val < k by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlt ↦ by
        by_contra hge; push Not at hge; linarith [sortedRootsDesc_antitone hk j.isLt hge],
      fun hjk ↦ sortedRootsDesc_strictAnti_of_nodup hnd j.isLt hk hjk⟩,
    card_fin_filter_lt hk.le]

/-- Weak sign-alternation criterion (`≥ 0`) for `f ≪ g`: allows `f` and `g` to share simple
roots of `g` by factoring out the common linear factors first. -/
theorem brandenInterlaces_of_eval_sortedRootsDesc_sign_nonneg {f g : ℝ[X]}
    (hg : g.IsPosLeadRealRooted) (hnd : g.roots.Nodup) (hlead : 0 < f.leadingCoeff)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1)
    (hsign : ∀ (k : ℕ) (hk : k < g.sortedRootsDesc.length),
      0 ≤ (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k]) :
    f.IsPosLeadRealRooted ∧ f.BrandenInterlaces g := by
  classical
  set S : Finset ℝ := g.roots.toFinset.filter fun r ↦ f.eval r = 0
  set d : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hd_monic : d.Monic := monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r
  have hd_pos : d.IsPosLeadRealRooted :=
    ⟨Splits.prod fun r _ ↦ Splits.X_sub_C r, hd_monic.leadingCoeff ▸ zero_lt_one⟩
  have hd_dvd : ∀ p : ℝ[X], (∀ r ∈ S, p.eval r = 0) → d ∣ p := fun p hp ↦
    Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦
      ⟨C (r₂ - r₁)⁻¹, -C (r₂ - r₁)⁻¹, by
        rw [show C (r₂ - r₁)⁻¹ * (X - C r₁) + -C (r₂ - r₁)⁻¹ * (X - C r₂) =
          C (r₂ - r₁)⁻¹ * C (r₂ - r₁) by rw [C_sub]; ring,
          ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), C_1]⟩)
      fun r hr ↦ dvd_iff_isRoot.mpr (hp r hr)
  rcases hd_dvd f (fun r hr ↦ (Finset.mem_filter.mp hr).2) with ⟨f₀, hf₀_eq⟩
  rcases hd_dvd g (fun r hr ↦ (mem_roots hg.ne_zero).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)) with ⟨g₀, hg₀_eq⟩
  have hf₀_lead := leadingCoeff_pos_of_monic_mul hd_monic hf₀_eq hlead
  have hg₀_pos := isPosLeadRealRooted_of_dvd hg ⟨d, by rw [hg₀_eq, mul_comm]⟩
    (leadingCoeff_pos_of_monic_mul hd_monic hg₀_eq hg.leadingCoeff_pos)
  have hgroots : g.roots = S.val + g₀.roots := by
    rw [hg₀_eq, roots_mul (mul_ne_zero hd_pos.ne_zero hg₀_pos.ne_zero),
      show d = (S.val.map fun r ↦ X - C r).prod from rfl, roots_multiset_prod_X_sub_C]
  have hg₀_nd : g₀.roots.Nodup := (Multiset.nodup_add.mp (hgroots ▸ hnd)).2.1
  have hdeg₀ : g₀.natDegree = f₀.natDegree ∨ g₀.natDegree = f₀.natDegree + 1 := by
    have := hf₀_eq ▸ natDegree_mul hd_pos.ne_zero (leadingCoeff_ne_zero.mp hf₀_lead.ne')
    have := hg₀_eq ▸ natDegree_mul hd_pos.ne_zero hg₀_pos.ne_zero; omega
  have hsign₀ : ∀ (j : ℕ) (hj : j < g₀.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ j * f₀.eval g₀.sortedRootsDesc[j] := fun j hj ↦ by
    set r := g₀.sortedRootsDesc[j]
    have hr_g₀ : r ∈ g₀.roots := mem_sortedRootsDesc.mp (List.getElem_mem hj)
    have hr_notS : r ∉ S :=
      fun hS ↦ Multiset.disjoint_left.mp (Multiset.nodup_add.mp (hgroots ▸ hnd)).2.2 hS hr_g₀
    have hr_g : r ∈ g.roots := hgroots ▸ Multiset.mem_add.mpr (Or.inr hr_g₀)
    rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr_g) with ⟨k, hk, hgk⟩
    set s := (S.filter fun x ↦ r < x).card
    have hksj : k = s + j := by
      rw [show k = (g.roots.filter fun x ↦ r < x).card by
          rw [← hgk]; exact index_eq_card_filter_gt_of_nodup hnd hk,
        index_eq_card_filter_gt_of_nodup hg₀_nd hj, hgroots, Multiset.filter_add,
        Multiset.card_add]; rfl
    have hd_sign : 0 < (-1 : ℝ) ^ s * d.eval r := by
      rw [show (-1 : ℝ) ^ s = ∏ x ∈ S, if r < x then (-1 : ℝ) else 1 by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const],
        show d.eval r = ∏ x ∈ S, (r - x) by simp [d, eval_prod], ← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun x hx ↦ ?_
      have hne : r ≠ x := fun heq ↦ hr_notS (heq ▸ hx)
      split_ifs with hlt <;> [linarith; linarith [lt_of_le_of_ne (le_of_not_gt hlt) hne.symm]]
    have hf_pos : 0 < (-1 : ℝ) ^ k * f.eval r := lt_of_le_of_ne (hgk ▸ hsign k hk) fun heq ↦
      hr_notS (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr_g,
        (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero k (by norm_num))⟩)
    exact pos_of_mul_pos_right (by
      rwa [show ((-1 : ℝ) ^ s * d.eval r) * ((-1 : ℝ) ^ j * f₀.eval r) =
        (-1 : ℝ) ^ k * f.eval r by rw [hksj, pow_add, hf₀_eq, eval_mul]; ring]) hd_sign.le
  rcases brandenInterlaces_of_eval_sortedRootsDesc_sign hg₀_pos hg₀_nd hf₀_lead
    hdeg₀ hsign₀ with ⟨hf₀_pos, hint₀⟩
  rw [hf₀_eq, hg₀_eq]
  exact ⟨isPosLeadRealRooted_mul hd_pos hf₀_pos, hint₀.mul_common_left hd_pos⟩

/-- The interlacing polynomial Wronskian `W(g, f) = g' f - g f'`, opposite in sign to
`Polynomial.wronskian`. -/
noncomputable def interlacingWronskian {R : Type*} [CommRing R] (g f : R[X]) : R[X] :=
  g.derivative * f - g * f.derivative

lemma interlacingWronskian_def {R : Type*} [CommRing R] (g f : R[X]) :
    interlacingWronskian g f = g.derivative * f - g * f.derivative := rfl

/-- `Polynomial.interlacingWronskian` equals `Polynomial.wronskian` with swapped arguments. -/
lemma interlacingWronskian_eq_wronskian_swap {R : Type*} [CommRing R] (f g : R[X]) :
    f.interlacingWronskian g = g.wronskian f := by
  simp only [interlacingWronskian, wronskian]; ring

/-- `Polynomial.interlacingWronskian` is the negation of `Polynomial.wronskian`. -/
lemma interlacingWronskian_eq_neg_wronskian {R : Type*} [CommRing R] (f g : R[X]) :
    f.interlacingWronskian g = -f.wronskian g := by
  simp only [interlacingWronskian, wronskian]; ring

@[simp, grind =] lemma eval_interlacingWronskian {R : Type*} [CommRing R] (g f : R[X]) (x : R) :
    (interlacingWronskian g f).eval x =
      g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x := by
  simp [interlacingWronskian]

@[simp] lemma interlacingWronskian_self {R : Type*} [CommRing R] (g : R[X]) :
    interlacingWronskian g g = 0 := by
  rw [interlacingWronskian, mul_comm, sub_self]

/-- The interlacing Wronskian is additive in its second argument. -/
lemma interlacingWronskian_add_right {R : Type*} [CommRing R] (g f₁ f₂ : R[X]) :
    interlacingWronskian g (f₁ + f₂) = interlacingWronskian g f₁ + interlacingWronskian g f₂ := by
  simp only [interlacingWronskian, derivative_add]; ring

/-- The interlacing Wronskian is scalar-homogeneous in its second argument. -/
lemma interlacingWronskian_C_mul_right {R : Type*} [CommRing R] (g f : R[X]) (c : R) :
    interlacingWronskian g (C c * f) = C c * interlacingWronskian g f := by
  simp only [interlacingWronskian, derivative_mul, derivative_C, zero_mul, zero_add]; ring

/-- The interlacing Wronskian distributes over finite sums in its second argument. -/
lemma interlacingWronskian_sum_right {R ι : Type*} [CommRing R] (g : R[X]) (s : Finset ι)
    (f : ι → R[X]) :
    interlacingWronskian g (∑ i ∈ s, f i) = ∑ i ∈ s, interlacingWronskian g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [interlacingWronskian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, interlacingWronskian_add_right, ih]

/-- Scaling both arguments by a common polynomial `d` scales the interlacing Wronskian by
`d ^ 2`. -/
lemma interlacingWronskian_mul_common {R : Type*} [CommRing R] (d g f : R[X]) :
    interlacingWronskian (d * g) (d * f) = d ^ 2 * interlacingWronskian g f := by
  simp only [interlacingWronskian, derivative_mul]; ring

/-- Partial-fraction sum-of-squares identity for the interlacing Wronskian `W(g, f)` when `g` is
positive-leading real-rooted with simple roots and `deg f ≤ deg g`. -/
theorem interlacingWronskian_eq_sum_sq_of_nodup {f g : ℝ[X]} (hg : g.IsPosLeadRealRooted)
    (hnd : g.roots.Nodup) (hdeg : f.natDegree ≤ g.natDegree) :
    interlacingWronskian g f =
      ∑ i : Fin g.sortedRootsDesc.length,
        C (f.eval g.sortedRootsDesc[i.val] / g.derivative.eval g.sortedRootsDesc[i.val]) *
          (C g.leadingCoeff *
            ∏ j ∈ Finset.univ.erase i, (X - C g.sortedRootsDesc[j.val])) ^ 2 := by
  let q : Fin g.sortedRootsDesc.length → ℝ[X] := fun i ↦
    C g.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C g.sortedRootsDesc[j.val])
  have hq_mul : ∀ i, (X - C g.sortedRootsDesc[i.val]) * q i = g := fun i ↦
    (eq_X_sub_C_mul_prod_erase hg.splits i).symm
  have hq_wron : ∀ i, interlacingWronskian g (q i) = (q i) ^ 2 := fun i ↦ by
    have hd : g.derivative = q i + (X - C g.sortedRootsDesc[i.val]) * (q i).derivative := by
      simpa [derivative_mul, derivative_sub, derivative_X, derivative_C] using
        congrArg derivative (hq_mul i).symm
    rw [interlacingWronskian, hd]; conv_lhs => rhs; rw [← hq_mul i]
    ring
  let c₀ : ℝ := if f.natDegree = g.natDegree then f.leadingCoeff / g.leadingCoeff else 0
  let r : ℝ[X] := f - C c₀ * g
  let P : ℝ[X] := ∑ i : Fin g.sortedRootsDesc.length,
    C (f.eval g.sortedRootsDesc[i.val] / g.derivative.eval g.sortedRootsDesc[i.val]) * q i
  have hP_eq_r : P = r := by
    by_contra hne; have hsub0 : P - r ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_r : r.degree < g.degree := by
      rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]; intro k hk
      simp only [r, c₀, coeff_sub, coeff_C_mul]
      by_cases heq : f.natDegree = g.natDegree
      · simp only [heq, ↓reduceIte]
        rcases eq_or_lt_of_le hk with rfl | hgt
        · rw [show f.coeff g.natDegree = f.leadingCoeff by rw [leadingCoeff, heq],
            show g.coeff g.natDegree = g.leadingCoeff from rfl,
            div_mul_cancel₀ _ hg.leadingCoeff_pos.ne', sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt hgt,
            mul_zero, sub_zero]
      · simp only [heq, ↓reduceIte, zero_mul, sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hdeg_P : P.degree < g.degree := lt_of_le_of_lt (degree_sum_le _ _)
      ((Finset.sup_lt_iff (by rw [degree_eq_natDegree hg.ne_zero]; exact WithBot.bot_lt_coe _)).mpr
        fun i _ ↦ lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le))
          (by
            have hne_q : q i ≠ 0 := fun h0 ↦
              hg.ne_zero (by have := hq_mul i; rw [h0, mul_zero] at this; exact this.symm)
            have h1 := congrArg natDegree (hq_mul i).symm
            rw [natDegree_mul (X_sub_C_ne_zero _) hne_q, natDegree_X_sub_C] at h1
            have hlt : (q i).natDegree < g.natDegree := by omega
            rw [degree_eq_natDegree hne_q, degree_eq_natDegree hg.ne_zero]
            exact WithBot.coe_lt_coe.mpr hlt))
    have hdeg_sub : (P - r).natDegree < g.natDegree := by
      have hlt := lt_of_le_of_lt (degree_sub_le P r) (max_lt hdeg_P hdeg_r)
      rw [degree_eq_natDegree hsub0, degree_eq_natDegree hg.ne_zero] at hlt; exact_mod_cast hlt
    have hle_roots : g.roots ≤ (P - r).roots := Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x ∈ g.roots
      · have := (Multiset.nodup_iff_count_eq_one.mp hnd) x hx
        rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hx) with ⟨i, hi, rfl⟩
        have hgb : g.eval g.sortedRootsDesc[i] = 0 := (mem_roots hg.ne_zero).mp hx
        have hPe : P.eval g.sortedRootsDesc[i] = f.eval g.sortedRootsDesc[i] := by
          change (evalRingHom g.sortedRootsDesc[i]) P = f.eval g.sortedRootsDesc[i]
          simp only [P, map_sum, coe_evalRingHom, eval_mul, eval_C]
          rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hji ↦ by
              simp only [q, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
              rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩)
                (sub_self _), mul_zero, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
            show (q ⟨i, hi⟩).eval g.sortedRootsDesc[i] =
              g.derivative.eval g.sortedRootsDesc[i] by
              rw [eval_derivative_sortedRootsDesc hg.splits ⟨i, hi⟩]; simp [q, eval_prod],
            div_mul_cancel₀ _ fun h0 ↦ by
              have := eval_derivative_sortedRootsDesc_sign_pos hg hnd hi
              rw [h0, mul_zero] at this; exact lt_irrefl 0 this]
        have : 1 ≤ (P - r).roots.count g.sortedRootsDesc[i] :=
          Multiset.one_le_count_iff_mem.mpr ((mem_roots hsub0).mpr (by simp [r, hgb, hPe]))
        omega
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    have hcard := Multiset.card_le_card hle_roots
    have := card_roots' (P - r); rw [hg.card_roots_eq_natDegree] at hcard; omega
  conv_lhs => rw [show f = C c₀ * g + P by rw [hP_eq_r]; simp [r]]
  rw [interlacingWronskian_add_right, interlacingWronskian_C_mul_right, interlacingWronskian_self,
    mul_zero, zero_add, interlacingWronskian_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [interlacingWronskian_C_mul_right, hq_wron i]

/-- For coprime positive-leading real-rooted `f ≪ g` with `deg g > 0`, the interlacing Wronskian
`W(g, f)(x)` is strictly positive for all `x ∈ ℝ`. -/
theorem interlacingWronskian_eval_pos_of_brandenInterlaces_of_isCoprime {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hcop : IsCoprime f g)
    (h : f.BrandenInterlaces g) (hdeg : 0 < g.natDegree) (x : ℝ) :
    0 < (interlacingWronskian g f).eval x := by
  have hint := h.hasInterlacingRoots hf.ne_zero hg.ne_zero
  have hnd := hint.nodup_right_of_isCoprime hf.ne_zero hg.ne_zero hcop
  have hfg_deg : f.natDegree ≤ g.natDegree := by
    rcases hint.natDegree_eq_or_succ hf.splits hg.splits with h1 | h1 <;> omega
  rw [interlacingWronskian_eq_sum_sq_of_nodup hg hnd hfg_deg]
  change 0 < (evalRingHom x) _; rw [map_sum]
  have := length_sortedRootsDesc_of_splits hg.splits
  have hcp : ∀ i : Fin g.sortedRootsDesc.length,
      0 < f.eval g.sortedRootsDesc[i.val] / g.derivative.eval g.sortedRootsDesc[i.val] :=
    fun i ↦ by
      have hdiv := div_pos
        (eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hf hg hcop h i.isLt)
        (eval_derivative_sortedRootsDesc_sign_pos hg hnd i.isLt)
      rwa [mul_div_mul_left _ _ (pow_ne_zero i.val (by norm_num : (-1 : ℝ) ≠ 0))] at hdiv
  rcases (by
    by_cases hx : ∃ i : Fin g.sortedRootsDesc.length, x = g.sortedRootsDesc[i.val]
    · rcases hx with ⟨i, rfl⟩
      exact ⟨i, fun j hj heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext
        ((List.Nodup.getElem_inj_iff ((nodup_sortedRootsDesc_iff g).mpr hnd)).mp heq).symm)⟩
    · push Not at hx; exact ⟨⟨0, by omega⟩, fun j _ ↦ hx j⟩ :
      ∃ i : Fin g.sortedRootsDesc.length,
        ∀ j ∈ Finset.univ.erase i, x ≠ g.sortedRootsDesc[j.val]) with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ ↦ by
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow]
      exact mul_nonneg (hcp i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, by
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_prod, eval_sub, eval_X]
      exact mul_pos (hcp i₀) (sq_pos_of_ne_zero (mul_ne_zero hg.leadingCoeff_pos.ne'
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hi₀ j hj))))⟩

/-- For any positive-leading real-rooted `f ≪ g`, the interlacing Wronskian `W(g, f)(x)` is
nonnegative for all `x ∈ ℝ`. -/
theorem interlacingWronskian_eval_nonneg_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    (x : ℝ) : 0 ≤ (interlacingWronskian g f).eval x := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf hg with
    ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩
  have h₀ := (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp h
  rw [interlacingWronskian_mul_common, eval_mul, eval_pow]; refine mul_nonneg (sq_nonneg _) ?_
  rcases Nat.eq_zero_or_pos g₀.natDegree with hdeg0 | hdeg_pos
  · have hfd0 : f₀.natDegree = 0 := by
      rcases h₀.natDegree_eq_or_succ hf₀.ne_zero hg₀.ne_zero with h1 | h1 <;> omega
    rw [eq_C_of_natDegree_eq_zero hdeg0, eq_C_of_natDegree_eq_zero hfd0]
    simp [interlacingWronskian]
  · exact (interlacingWronskian_eval_pos_of_brandenInterlaces_of_isCoprime
      hf₀ hg₀ hcop h₀ hdeg_pos x).le

/-- Interlacing Wronskian nonnegativity criterion for `f ≪ g` when `g` has simple roots. -/
theorem brandenInterlaces_of_interlacingWronskian_eval_nonneg {f g : ℝ[X]}
    (hg : g.IsPosLeadRealRooted) (hnd : g.roots.Nodup) (hlead : 0 < f.leadingCoeff)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1)
    (hw : ∀ x : ℝ, 0 ≤ (interlacingWronskian g f).eval x) :
    f.IsPosLeadRealRooted ∧ f.BrandenInterlaces g :=
  brandenInterlaces_of_eval_sortedRootsDesc_sign_nonneg hg hnd hlead hdeg fun k hk ↦ by
    have hw_k := hw g.sortedRootsDesc[k]
    have hgb : g.eval g.sortedRootsDesc[k] = 0 :=
      (mem_roots hg.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    rw [eval_interlacingWronskian, hgb, zero_mul, sub_zero] at hw_k
    have := eval_derivative_sortedRootsDesc_sign_pos hg hnd hk; have := neg_one_pow_mul_self k
    exact nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤
      ((-1 : ℝ) ^ k * g.derivative.eval g.sortedRootsDesc[k]) *
        ((-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k])) ‹_›

end SignAlternationAndWronskian

/-! ### Positive-cone interlacing and Obreschkoff's theorem -/

section Obreschkoff

private lemma eval_linearCombination_sign_pos {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hcop : IsCoprime f g)
    (h : f.BrandenInterlaces g) {α : ℝ} (hα : 0 < α) (β : ℝ) {k : ℕ}
    (hk : k < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ k * (C α * f + C β * g).eval g.sortedRootsDesc[k] := by
  have hgb : g.eval g.sortedRootsDesc[k] = 0 :=
    (mem_roots hg.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
  rw [show (-1 : ℝ) ^ k * (C α * f + C β * g).eval g.sortedRootsDesc[k] =
      α * ((-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k]) by
    simp only [eval_add, eval_mul, eval_C, hgb, mul_zero, add_zero]; ring]
  exact mul_pos hα
    (eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hf hg hcop h hk)

/-- Positive-cone interlacing: if `f ≪ g` for positive-leading real-rooted `f, g` and
`α, β ≥ 0` with `α + β > 0`, then `α f + β g` is positive-leading real-rooted and
`f ≪ α f + β g ≪ g`. -/
theorem brandenInterlaces_linearCombination_of_nonneg {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (C α * f + C β * g).IsPosLeadRealRooted ∧
      f.BrandenInterlaces (C α * f + C β * g) ∧
      (C α * f + C β * g).BrandenInterlaces g := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf hg with
    ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩
  have h₀ := (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp h
  rw [show C α * (d * f₀) + C β * (d * g₀) = d * (C α * f₀ + C β * g₀) by ring,
    brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd,
    brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd]
  suffices hcore : (C α * f₀ + C β * g₀).IsPosLeadRealRooted ∧
      f₀.BrandenInterlaces (C α * f₀ + C β * g₀) ∧
      (C α * f₀ + C β * g₀).BrandenInterlaces g₀ from
    ⟨isPosLeadRealRooted_mul hd hcore.1, hcore.2.1, hcore.2.2⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hβ_pos : 0 < β := by linarith
    simpa only [C_0, zero_mul, zero_add] using ⟨isPosLeadRealRooted_C_mul hβ_pos hg₀,
      h₀.mul_C_right hβ_pos, (brandenInterlaces_self hg₀).mul_C_left hβ_pos⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa only [C_0, zero_mul, add_zero] using ⟨isPosLeadRealRooted_C_mul hα_pos hf₀,
      (brandenInterlaces_self hf₀).mul_C_right hα_pos, h₀.mul_C_left hα_pos⟩
  set h₀_lin : ℝ[X] := C α * f₀ + C β * g₀
  have hdeg_fg := h₀.natDegree_eq_or_succ hf₀.ne_zero hg₀.ne_zero
  have hdeg_h : h₀_lin.natDegree = g₀.natDegree ∧ 0 < h₀_lin.leadingCoeff := by
    rcases hdeg_fg with heq | hsucc
    · have hle : h₀_lin.natDegree ≤ g₀.natDegree := (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans heq.ge) (natDegree_C_mul_le _ _))
      have hcp : 0 < h₀_lin.coeff g₀.natDegree := by
        simp only [h₀_lin, coeff_add, coeff_C_mul,
          show f₀.coeff g₀.natDegree = f₀.leadingCoeff by rw [leadingCoeff, heq]]
        exact add_pos (mul_pos hα_pos hf₀.leadingCoeff_pos)
          (mul_pos hβ_pos hg₀.leadingCoeff_pos)
      have heq' := le_antisymm hle (le_natDegree_of_ne_zero hcp.ne')
      exact ⟨heq', by rwa [leadingCoeff, heq']⟩
    · have hlt : (C α * f₀).natDegree < (C β * g₀).natDegree := by
        rw [natDegree_C_mul hα_pos.ne', natDegree_C_mul hβ_pos.ne']; omega
      exact ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul hβ_pos.ne'], by
        rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), leadingCoeff_mul, leadingCoeff_C]
        exact mul_pos hβ_pos hg₀.leadingCoeff_pos⟩
  have hint := h₀.hasInterlacingRoots hf₀.ne_zero hg₀.ne_zero
  have hright := brandenInterlaces_of_eval_sortedRootsDesc_sign hg₀
    (hint.nodup_right_of_isCoprime hf₀.ne_zero hg₀.ne_zero hcop) hdeg_h.2 (Or.inl hdeg_h.1.symm)
    fun _ hk ↦ eval_linearCombination_sign_pos hf₀ hg₀ hcop h₀ hα_pos β hk
  have hleft := brandenInterlaces_right_of_eval_sortedRootsDesc_sign hf₀
    (hint.nodup_left_of_isCoprime hf₀.ne_zero hg₀.ne_zero hcop) hdeg_h.2
    (by rw [hdeg_h.1]; exact hdeg_fg) fun k hk ↦ by
      have hfa : f₀.eval f₀.sortedRootsDesc[k] = 0 :=
        (mem_roots hf₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
      rw [show (-1 : ℝ) ^ (k + 1) * h₀_lin.eval f₀.sortedRootsDesc[k] =
        β * ((-1 : ℝ) ^ (k + 1) * g₀.eval f₀.sortedRootsDesc[k]) by
        simp only [h₀_lin, eval_add, eval_mul, eval_C, hfa, mul_zero, zero_add]; ring]
      exact mul_pos hβ_pos (eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime
        hf₀ hg₀ hcop h₀ hk)
  exact ⟨hright.1, hleft.2, hright.2⟩

/-- Forward direction of Obreschkoff's theorem: if `f ≪ g` for positive-leading real-rooted
`f, g`, then every real linear combination `α f + β g` splits over `ℝ`. -/
theorem splits_linearCombination_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    (α β : ℝ) : (C α * f + C β * g).Splits := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf hg with
    ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩
  have h₀ := (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp h
  rw [show C α * (d * f₀) + C β * (d * g₀) = d * (C α * f₀ + C β * g₀) by ring,
    splits_mul_iff_right hd.ne_zero hd.splits]
  rcases eq_or_ne α 0 with rfl | hα; · simp [hg₀.splits.C_mul]
  rcases eq_or_ne β 0 with rfl | hβ; · simp [hf₀.splits.C_mul]
  wlog hα_pos : 0 < α generalizing α β
  · have hneg := this (-α) (-β) (neg_ne_zero.mpr hα) (neg_ne_zero.mpr hβ)
      (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hα_pos) hα))
    rw [← splits_neg_iff]; convert hneg using 1; simp [map_neg]; ring
  set hlin : ℝ[X] := C α * f₀ + C β * g₀
  by_cases hlin0 : hlin = 0; · rw [hlin0]; exact Splits.zero
  have hnd_g := (h₀.hasInterlacingRoots hf₀.ne_zero hg₀.ne_zero).nodup_right_of_isCoprime
    hf₀.ne_zero hg₀.ne_zero hcop
  have hdeg_fg := h₀.natDegree_eq_or_succ hf₀.ne_zero hg₀.ne_zero
  have hdeg_le : hlin.natDegree ≤ g₀.natDegree := (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by omega)) (natDegree_C_mul_le _ _))
  have hsign : ∀ (k : ℕ) (hk : k < g₀.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * hlin.eval g₀.sortedRootsDesc[k] := fun _ hk ↦
    eval_linearCombination_sign_pos hf₀ hg₀ hcop h₀ hα_pos β hk
  rcases eq_or_lt_of_le hdeg_le with hdeg_eq | hdeg_lt
  · rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hlin0) with hneg | hpos
    · exact splits_neg_iff.mp (brandenInterlaces_right_of_eval_sortedRootsDesc_sign hg₀ hnd_g
        (by rw [leadingCoeff_neg]; linarith) (Or.inl (by rw [natDegree_neg, hdeg_eq]))
        fun k hk ↦ by rw [eval_neg, pow_succ]; linarith [hsign k hk]).1.splits
    · exact (brandenInterlaces_of_eval_sortedRootsDesc_sign hg₀ hnd_g hpos
        (Or.inl hdeg_eq.symm) hsign).1.splits
  · rcases exists_strictAnti_mid_roots hnd_g hsign with ⟨rs, hrs_len, hanti, hroots, _⟩
    have := length_sortedRootsDesc_of_splits hg₀.splits
    have := Multiset.card_le_card (le_roots_of_strictAnti_roots hlin0 hanti hroots)
    rw [Multiset.coe_card] at this
    exact splits_iff_card_roots.mpr (le_antisymm (card_roots' hlin) (by omega))

private lemma aeval_complex_ne_zero_of_splits_of_im_pos {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : p.Splits) {z : ℂ} (hz : 0 < z.im) : aeval z p ≠ 0 := by
  rw [hp.eq_prod_roots, map_mul, map_multiset_prod, aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0))
    (Multiset.prod_ne_zero fun h0 ↦ ?_)
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩
  rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
  simp only [map_sub, aeval_X, aeval_C] at hq0
  have := congrArg Complex.im hq0; simp at this; linarith

private lemma aeval_complex_ofReal (p : ℝ[X]) (r : ℝ) :
    aeval (r : ℂ) p = ((Polynomial.eval r p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp

private lemma ofReal_mul_im (c : ℝ) (z : ℂ) : ((c : ℂ) * z).im = c * z.im := by simp

private lemma tendsto_aeval_div_pow_atTop (p : ℝ[X]) (u : ℂ) :
    Filter.Tendsto (fun R : ℝ ↦ aeval ((R : ℂ) * u) p / (R : ℂ) ^ p.natDegree)
      Filter.atTop (nhds ((p.leadingCoeff : ℂ) * u ^ p.natDegree)) := by
  have heq : ∀ᶠ R : ℝ in Filter.atTop,
      aeval ((R : ℂ) * u) p / (R : ℂ) ^ p.natDegree =
        (∑ i ∈ Finset.range p.natDegree,
          (p.coeff i : ℂ) * u ^ i * ((R : ℂ) ^ (p.natDegree - i))⁻¹) +
        (p.leadingCoeff : ℂ) * u ^ p.natDegree := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [aeval_eq_sum_range, Finset.sum_range_succ, add_div, div_eq_mul_inv, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Complex.real_smul, mul_pow, show (R : ℂ) ^ p.natDegree =
        (R : ℂ) ^ i * (R : ℂ) ^ (p.natDegree - i) by
          rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hi).le]]
      field_simp [hRc]
    · rw [Complex.real_smul, mul_pow]; field_simp [hRc]; rw [leadingCoeff]; ring
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hsum : ∀ n ≤ p.natDegree, Filter.Tendsto (fun R : ℝ ↦ ∑ i ∈ Finset.range n,
      (p.coeff i : ℂ) * u ^ i * ((R : ℂ) ^ (p.natDegree - i))⁻¹) Filter.atTop (nhds 0) := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      have hpos : 0 < p.natDegree - m := by omega
      have hinv : Filter.Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (p.natDegree - m))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, zero_pow hpos.ne', inv_pow, Complex.ofReal_inv,
          Complex.ofReal_pow] using Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.pow (p.natDegree - m))
      simpa [Finset.sum_range_succ] using (ih (by omega)).add (tendsto_const_nhds.mul hinv)
  simpa using (hsum p.natDegree le_rfl).add tendsto_const_nhds

private lemma exists_upper_unit_pow_im {k : ℕ} (hk : 1 ≤ k) :
    (∃ u : ℂ, 0 < u.im ∧ (u ^ k).im = 1 ∧ ((u ^ k)⁻¹).im = -1) ∧
    (2 ≤ k → ∃ u : ℂ, 0 < u.im ∧ ((u ^ k)⁻¹).im = 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have him_exp : ∀ α : ℝ, (Complex.exp ((α : ℂ) * Complex.I)).im = Real.sin α :=
    fun α ↦ by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hcalc : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      let u := Complex.exp ((θ : ℂ) * Complex.I)
      0 < u.im ∧ (u ^ k).im = Real.sin (k * θ) ∧ ((u ^ k)⁻¹).im = -Real.sin (k * θ) :=
    fun θ hθ0 hθpi ↦
      ⟨by rw [him_exp]; exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi,
       by rw [← Complex.exp_natCast_mul, show (k : ℂ) * ((θ : ℂ) * Complex.I) =
            (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, him_exp],
       by rw [← Complex.exp_natCast_mul, ← Complex.exp_neg,
            show -((k : ℂ) * ((θ : ℂ) * Complex.I)) =
              ((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            him_exp, Real.sin_neg]⟩
  refine ⟨?_, fun hk2 ↦ ?_⟩
  · have h := hcalc (Real.pi / (2 * k)) (div_pos Real.pi_pos (by positivity))
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    rw [show (k : ℝ) * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp [hk_pos.ne'],
      Real.sin_pi_div_two] at h; exact ⟨_, h⟩
  · have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk2
    have h := hcalc (3 * Real.pi / (2 * k)) (div_pos (by positivity) (by positivity))
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    rw [show (k : ℝ) * (3 * Real.pi / (2 * k)) = Real.pi / 2 + Real.pi by
        field_simp [hk_pos.ne']; ring, Real.sin_add_pi, Real.sin_pi_div_two] at h
    exact ⟨_, h.1, by linarith [h.2.2]⟩

private lemma brandenInterlaces_of_im_div_neg {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hcop : IsCoprime f g)
    (him : ∀ z : ℂ, 0 < z.im → (aeval z f / aeval z g).im < 0) : f.BrandenInterlaces g := by
  have him_asymp : ∀ u : ℂ, 0 < u.im → (u ^ f.natDegree / u ^ g.natDegree).im ≤ 0 := by
    intro u hu; have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    have hdiv := (tendsto_aeval_div_pow_atTop f u).div (tendsto_aeval_div_pow_atTop g u)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hg.leadingCoeff_pos.ne') (pow_ne_zero _ hu_ne))
    have hle : ((f.leadingCoeff : ℂ) * u ^ f.natDegree /
        ((g.leadingCoeff : ℂ) * u ^ g.natDegree)).im ≤ 0 :=
      le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hdiv) <| by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        dsimp only [Function.comp_apply, Pi.div_apply]
        rw [show aeval ((R : ℂ) * u) f / (R : ℂ) ^ f.natDegree /
            (aeval ((R : ℂ) * u) g / (R : ℂ) ^ g.natDegree) =
            ((R ^ g.natDegree / R ^ f.natDegree : ℝ) : ℂ) *
              (aeval ((R : ℂ) * u) f / aeval ((R : ℂ) * u) g) by push_cast; field_simp [hRc],
          ofReal_mul_im]
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (pow_nonneg hR.le _) (pow_nonneg hR.le _))
          (him _ (by simp [mul_pos hR hu])).le
    rw [show (f.leadingCoeff : ℂ) * u ^ f.natDegree /
        ((g.leadingCoeff : ℂ) * u ^ g.natDegree) =
        ((f.leadingCoeff / g.leadingCoeff : ℝ) : ℂ) * (u ^ f.natDegree / u ^ g.natDegree) by
        push_cast; ring, ofReal_mul_im] at hle
    exact nonpos_of_mul_nonpos_right hle (div_pos hf.leadingCoeff_pos hg.leadingCoeff_pos)
  have hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1 := by
    by_contra hnot
    rcases lt_or_gt_of_ne (show g.natDegree ≠ f.natDegree by omega) with hlt | hgt
    · rcases (exists_upper_unit_pow_im (k := f.natDegree - g.natDegree) (by omega)).1 with
        ⟨u, hu, hu1, _⟩
      have hdiv : u ^ f.natDegree / u ^ g.natDegree = u ^ (f.natDegree - g.natDegree) := by
        conv_lhs => rw [show f.natDegree = (f.natDegree - g.natDegree) + g.natDegree by omega]
        rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ fun h0 ↦ by simp [h0] at hu)]
      linarith [him_asymp u hu, hdiv ▸ hu1]
    · rcases (exists_upper_unit_pow_im (k := g.natDegree - f.natDegree) (by omega)).2 (by omega)
        with ⟨u, hu, hu1⟩
      have hdiv : u ^ f.natDegree / u ^ g.natDegree = (u ^ (g.natDegree - f.natDegree))⁻¹ := by
        conv_lhs => rw [show g.natDegree = f.natDegree + (g.natDegree - f.natDegree) by omega]
        rw [pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ fun h0 ↦ by simp [h0] at hu),
          one_div]
      linarith [him_asymp u hu, hdiv ▸ hu1]
  have hloc : ∀ (r : ℝ) (q : ℝ[X]) (k : ℕ), g = (X - C r) ^ k * q → q.eval r ≠ 0 →
      ∀ u : ℂ, 0 < u.im → (f.eval r / q.eval r) * ((u ^ k)⁻¹).im ≤ 0 := by
    intro r q k hgeq hqr u hu; have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    let φ : ℝ → ℂ := fun ε ↦
      aeval ((r : ℂ) + (ε : ℂ) * u) f / (u ^ k * aeval ((r : ℂ) + (ε : ℂ) * u) q)
    have hcont : ContinuousAt φ 0 := by
      have hm : ContinuousAt (fun ε : ℝ ↦ (r : ℂ) + (ε : ℂ) * u) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact (f.continuous_aeval.continuousAt.comp hm).div
        (continuousAt_const.mul (q.continuous_aeval.continuousAt.comp hm))
        (by simp [aeval_complex_ofReal, pow_ne_zero _ hu_ne, hqr])
    have hle : (φ 0).im ≤ 0 := le_of_tendsto
      ((Complex.continuous_im.continuousAt.comp hcont).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) <| by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : (0 : ℝ) < ε := hε
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      have hge : aeval ((r : ℂ) + (ε : ℂ) * u) g =
          (ε : ℂ) ^ k * (u ^ k * aeval ((r : ℂ) + (ε : ℂ) * u) q) := by
        rw [hgeq, map_mul, map_pow, map_sub, aeval_X, aeval_C,
          show (algebraMap ℝ ℂ) r = (r : ℂ) from rfl, add_sub_cancel_left, mul_pow, mul_assoc]
      dsimp only [Function.comp_apply]
      rw [show φ ε = ((ε ^ k : ℝ) : ℂ) *
          (aeval ((r : ℂ) + (ε : ℂ) * u) f / aeval ((r : ℂ) + (ε : ℂ) * u) g) by
          dsimp [φ]; rw [hge]; push_cast; field_simp [hε_ne], ofReal_mul_im]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε_pos.le k)
        (him _ (by simp [mul_pos hε_pos hu])).le
    rwa [show φ 0 = ((f.eval r / q.eval r : ℝ) : ℂ) * (u ^ k)⁻¹ by
      simp only [φ, Complex.ofReal_zero, zero_mul, add_zero, aeval_complex_ofReal]
      push_cast; field_simp [pow_ne_zero k hu_ne, Complex.ofReal_ne_zero.mpr hqr],
      ofReal_mul_im] at hle
  have hnd : g.roots.Nodup := Multiset.nodup_iff_count_eq_one.mpr fun r hr ↦ by
    rw [count_roots]; set k := g.rootMultiplicity r
    have hk_pos : 1 ≤ k := (rootMultiplicity_pos hg.ne_zero).mpr ((mem_roots hg.ne_zero).mp hr)
    by_contra hne1
    rcases g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg.ne_zero r with ⟨q, hgeq, hndvd⟩
    have hqr : q.eval r ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
    have hfr : f.eval r ≠ 0 := fun h0 ↦
      not_common_root_of_isCoprime hcop r h0 ((mem_roots hg.ne_zero).mp hr)
    rcases (exists_upper_unit_pow_im hk_pos).1 with ⟨u₁, hu₁, _, hu₁_im⟩
    rcases (exists_upper_unit_pow_im hk_pos).2 (by omega) with ⟨u₂, hu₂, hu₂_im⟩
    have h1 := hloc r q k hgeq hqr u₁ hu₁; rw [hu₁_im] at h1
    have h2 := hloc r q k hgeq hqr u₂ hu₂; rw [hu₂_im] at h2
    exact div_ne_zero hfr hqr (by linarith)
  refine (brandenInterlaces_of_eval_sortedRootsDesc_sign hg hnd hf.leadingCoeff_pos hdeg
    fun j hj ↦ ?_).2
  set idx : Fin g.sortedRootsDesc.length := ⟨j, hj⟩; set r := g.sortedRootsDesc[j]
  set q := C g.leadingCoeff * ∏ i ∈ Finset.univ.erase idx, (X - C g.sortedRootsDesc[i.val])
  have hqr_eq : q.eval r = g.derivative.eval r := by
    rw [eval_derivative_sortedRootsDesc hg.splits idx]; simp [q, r, idx, eval_prod]
  have hd_pos := eval_derivative_sortedRootsDesc_sign_pos hg hnd hj
  have hqr_ne : q.eval r ≠ 0 := by rw [hqr_eq]; intro h0; simp [r, h0] at hd_pos
  have hfr_ne : f.eval r ≠ 0 := fun h0 ↦ not_common_root_of_isCoprime hcop r h0
    ((mem_roots hg.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hj)))
  have hI := hloc r q 1 (by rw [pow_one]; exact eq_X_sub_C_mul_prod_erase hg.splits idx)
    hqr_ne Complex.I (by simp)
  rw [pow_one, Complex.inv_I, Complex.neg_im, Complex.I_im] at hI
  have hmul := mul_pos (lt_of_le_of_ne (by rw [← hqr_eq]; linarith)
    (div_ne_zero hfr_ne (hqr_eq ▸ hqr_ne)).symm) hd_pos
  rwa [show f.eval r / g.derivative.eval r * ((-1 : ℝ) ^ j * g.derivative.eval r) =
    (-1 : ℝ) ^ j * f.eval r by field_simp [hqr_eq ▸ hqr_ne]] at hmul

/-- Converse direction of Obreschkoff's theorem: if every real linear combination `α f + β g` of
positive-leading real-rooted polynomials `f, g` splits over `ℝ`, then `f ≪ g` or `g ≪ f`. -/
theorem brandenInterlaces_or_of_splits_linearCombination {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (h : ∀ α β : ℝ, (C α * f + C β * g).Splits) :
    f.BrandenInterlaces g ∨ g.BrandenInterlaces f := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf hg with
    ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩
  rw [brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd,
    brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd]
  have h₀ : ∀ α β : ℝ, (C α * f₀ + C β * g₀).Splits := fun α β ↦ by
    have := h α β
    rwa [show C α * (d * f₀) + C β * (d * g₀) = d * (C α * f₀ + C β * g₀) by ring,
      splits_mul_iff_right hd.ne_zero hd.splits] at this
  by_cases hdeg0 : f₀.natDegree = 0 ∧ g₀.natDegree = 0
  · have := length_sortedRootsDesc_of_splits hf₀.splits
    have := length_sortedRootsDesc_of_splits hg₀.splits
    exact Or.inl (Or.inr (Or.inr
      ⟨hf₀, hg₀, Or.inl (by omega), fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩))
  have hlin_ne : ∀ t : ℝ, f₀ - C t * g₀ ≠ 0 := fun t h0 ↦ by
    have hfeq : f₀ = C t * g₀ := sub_eq_zero.mp h0
    have hgt0 : g₀.natDegree = 0 := natDegree_eq_zero_of_isUnit (by
      rcases hcop with ⟨u, v, huv⟩
      exact isUnit_iff_exists_inv.mpr ⟨u * C t + v, by rw [← huv, hfeq]; ring⟩)
    exact hdeg0 ⟨by have := hfeq ▸ natDegree_C_mul_le t g₀; omega, hgt0⟩
  have him_ne : ∀ z : ℂ, 0 < z.im → (aeval z f₀ / aeval z g₀).im ≠ 0 := by
    intro z hz him0; set w := aeval z f₀ / aeval z g₀
    have hg_ne := aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits hz
    have hw : (w.re : ℂ) = w := Complex.ext rfl (by simp [him0])
    exact aeval_complex_ne_zero_of_splits_of_im_pos (hlin_ne w.re)
      (by simpa [sub_eq_add_neg, map_neg] using h₀ 1 (-w.re)) hz (by
        rw [map_sub, map_mul, aeval_C, show (algebraMap ℝ ℂ) w.re = (w.re : ℂ) from rfl,
          hw, div_mul_cancel₀ _ hg_ne, sub_self])
  have hno_opp : ∀ z : ℂ, 0 < z.im → ¬ ((aeval Complex.I f₀ / aeval Complex.I g₀).im *
        (aeval z f₀ / aeval z g₀).im < 0) := fun z hz hopp ↦ by
    let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * z
    let ψ : ℝ → ℝ := fun t ↦ (aeval (γ t) f₀ / aeval (γ t) g₀).im
    have hγ_im : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).im := fun t ⟨ht0, ht1⟩ ↦ by
      simp only [γ, Complex.add_im, ofReal_mul_im, Complex.I_im, mul_one]
      rcases eq_or_lt_of_le ht0 with rfl | _ <;> nlinarith
    have hcont : ContinuousOn ψ (Set.Icc 0 1) := by
      have hγc : Continuous γ :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
      exact Complex.continuous_im.comp_continuousOn
        ((f₀.continuous_aeval.comp hγc).continuousOn.div
          (g₀.continuous_aeval.comp hγc).continuousOn fun t ht ↦
            aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits (hγ_im t ht))
    have hψ0 : ψ 0 = (aeval Complex.I f₀ / aeval Complex.I g₀).im := by simp [ψ, γ]
    have hψ1 : ψ 1 = (aeval z f₀ / aeval z g₀).im := by simp [ψ, γ]
    rcases lt_or_gt_of_ne (him_ne Complex.I (by simp)) with hneg | hpos
    · rcases intermediate_value_Icc zero_le_one hcont (show (0 : ℝ) ∈ Set.Icc (ψ 0) (ψ 1) by
          rw [hψ0, hψ1]; exact ⟨hneg.le, by nlinarith⟩) with ⟨t, ht, hzero⟩
      exact him_ne (γ t) (hγ_im t ht) hzero
    · rcases intermediate_value_Icc' zero_le_one hcont (show (0 : ℝ) ∈ Set.Icc (ψ 1) (ψ 0) by
          rw [hψ0, hψ1]; exact ⟨by nlinarith, hpos.le⟩) with ⟨t, ht, hzero⟩
      exact him_ne (γ t) (hγ_im t ht) hzero
  rcases lt_or_gt_of_ne (him_ne Complex.I (by simp)) with hneg | hpos
  · exact Or.inl (brandenInterlaces_of_im_div_neg hf₀ hg₀ hcop fun z hz ↦
      lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hno_opp z hz (by nlinarith))
        (him_ne z hz))
  · refine Or.inr (brandenInterlaces_of_im_div_neg hg₀ hf₀ hcop.symm fun z hz ↦ ?_)
    have hw_pos : 0 < (aeval z f₀ / aeval z g₀).im := lt_of_le_of_ne
      (by by_contra hlt; push Not at hlt; exact hno_opp z hz (by nlinarith)) (him_ne z hz).symm
    rw [show aeval z g₀ / aeval z f₀ = (aeval z f₀ / aeval z g₀)⁻¹ from
      (inv_div _ _).symm, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hw_pos) (Complex.normSq_pos.mpr (div_ne_zero
      (aeval_complex_ne_zero_of_splits_of_im_pos hf₀.ne_zero hf₀.splits hz)
      (aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits hz)))

/-- Obreschkoff's theorem (positive-leading form): for positive-leading real-rooted polynomials
`f, g ∈ ℝ[X]`, every real linear combination `α f + β g` splits over `ℝ` iff `f ≪ g` or
`g ≪ f`. -/
theorem splits_linearCombination_iff_brandenInterlaces_or {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) :
    (∀ α β : ℝ, (C α * f + C β * g).Splits) ↔
      f.BrandenInterlaces g ∨ g.BrandenInterlaces f :=
  ⟨brandenInterlaces_or_of_splits_linearCombination hf hg, fun h α β ↦
    h.elim (fun hfg ↦ splits_linearCombination_of_brandenInterlaces hf hg hfg α β) fun hgf ↦
      by rw [add_comm]; exact splits_linearCombination_of_brandenInterlaces hg hf hgf β α⟩

/-- Obreschkoff's theorem (general nonzero split form): for nonzero real polynomials `f, g`
that split over `ℝ`, every real linear combination `α f + β g` splits over `ℝ` if and only if
`f.HasInterlacingRoots g` or `g.HasInterlacingRoots f`. -/
theorem splits_linearCombination_iff_hasInterlacingRoots_or {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f.Splits) (hg : g.Splits) :
    (∀ α β : ℝ, (C α * f + C β * g).Splits) ↔
      f.HasInterlacingRoots g ∨ g.HasInterlacingRoots f := by
  have hfl := leadingCoeff_ne_zero.mpr hf0; have hgl := leadingCoeff_ne_zero.mpr hg0
  set f₁ : ℝ[X] := C f.leadingCoeff⁻¹ * f; set g₁ : ℝ[X] := C g.leadingCoeff⁻¹ * g
  have hpos : ∀ {p : ℝ[X]}, p.Splits → p.leadingCoeff ≠ 0 →
      (C p.leadingCoeff⁻¹ * p).IsPosLeadRealRooted := fun hp hpl ↦
    ⟨hp.C_mul _, by
      rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hpl]; exact zero_lt_one⟩
  have hf₁ := hpos hf hfl; have hg₁ := hpos hg hgl
  have hlin : (∀ α β : ℝ, (C α * f + C β * g).Splits) ↔
      (∀ α β : ℝ, (C α * f₁ + C β * g₁).Splits) :=
    ⟨(fun h α β ↦ by
        simpa [f₁, g₁, C_mul, mul_assoc] using
          h (α * f.leadingCoeff⁻¹) (β * g.leadingCoeff⁻¹)),
     (fun h α β ↦ by
        rw [show C α * f + C β * g =
            C (α * f.leadingCoeff) * f₁ + C (β * g.leadingCoeff) * g₁ by
          simp only [f₁, g₁, ← mul_assoc, ← C_mul]
          rw [mul_assoc α, mul_inv_cancel₀ hfl, mul_one, mul_assoc β, mul_inv_cancel₀ hgl,
            mul_one]]
        exact h _ _)⟩
  rw [hlin, splits_linearCombination_iff_brandenInterlaces_or hf₁ hg₁]
  have hbi : ∀ {p q : ℝ[X]} {a b : ℝ}, a ≠ 0 → b ≠ 0 →
      (C a * p).IsPosLeadRealRooted → (C b * q).IsPosLeadRealRooted →
      ((C a * p).BrandenInterlaces (C b * q) ↔ p.HasInterlacingRoots q) := fun ha hb hp hq ↦
    ⟨fun h ↦ by
      have := h.hasInterlacingRoots hp.ne_zero hq.ne_zero
      rwa [hasInterlacingRoots_C_mul_left ha, hasInterlacingRoots_C_mul_right hb] at this,
     fun h ↦ Or.inr (Or.inr ⟨hp, hq, (hasInterlacingRoots_C_mul_left ha _ _).mpr
      ((hasInterlacingRoots_C_mul_right hb _ _).mpr h)⟩)⟩
  rw [hbi (inv_ne_zero hfl) (inv_ne_zero hgl) hf₁ hg₁,
    hbi (inv_ne_zero hgl) (inv_ne_zero hfl) hg₁ hf₁]

end Obreschkoff

end Polynomial
