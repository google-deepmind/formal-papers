module

public import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Divisor Multiplicity and the Montgomery--Weyl Inequality

This module establishes factor-multiplicity bounds for coordinate-product fibers over integer shift
boxes, centered-residue estimates for sums of the sharp linear exponential bound
`Real.linearExpBound` under coprime rational approximation, and the Montgomery--Weyl inequality for
polynomial exponential sums `∑ j ∈ Ico 0 N, CircleMethod.stdExp (P.eval j)` together with its
uniform-exponent and textbook minor-arc bounds.

Subpolynomial divisor bounds are reused directly via `Nat.divisorRpowBoundConst` and
`Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow` from
`PaperLib.NumberTheory.SmoothNumbers.DivisorTotient`, and harmonic-sum bounds are obtained from
`harmonic_le_one_add_log` in `Mathlib.NumberTheory.Harmonic.Bounds`.

## Main declarations

* `PaperLib.Nat.prodTupleFiber`, `PaperLib.Nat.prodTupleFiber_def`,
  `PaperLib.Nat.mem_prodTupleFiber`, `PaperLib.Nat.card_prodTupleFiber_le_card_divisors_pow_pred`,
  `PaperLib.Nat.card_prodTupleFiber_le_card_divisors_pow`,
  `PaperLib.Nat.sum_piFinset_Ico_le_sum_Icc_card_divisors_pow_pred`,
  `PaperLib.Nat.sum_piFinset_Ico_le_sum_Icc_card_divisors_pow`: coordinate-product fibers over
  $[1, H)^r$, divisor-power cardinality bounds, and fiberwise sum inequalities.
* `PaperLib.Real.sum_Ico_linearExpBound_le`, `PaperLib.Real.sum_Icc_linearExpBound_le`: block
  and interval sums of `Real.linearExpBound` under coprime rational approximation.
* `PaperLib.Polynomial.weylExplicitConst`, `PaperLib.Polynomial.weylConst`,
  `PaperLib.Polynomial.norm_sum_stdExp_pow_le_of_rat_approx`,
  `PaperLib.Polynomial.norm_sum_stdExp_le_weylConst`,
  `PaperLib.Polynomial.exists_pos_norm_sum_stdExp_le_of_rat_approx`,
  `PaperLib.Polynomial.norm_sum_stdExp_le_of_natDegree_le`,
  `PaperLib.Polynomial.norm_sum_stdExp_le_of_mem_Icc`,
  `PaperLib.Polynomial.norm_sum_stdExp_le_of_le_pow_sub_one`: explicit constants and un-rooted,
  rooted, uniform-exponent, and minor-arc Montgomery--Weyl polynomial exponential sum bounds.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* R. C. Vaughan, *The Hardy--Littlewood Method*, 2nd ed., Cambridge University Press, 1997.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Springer, 1980.
* N. M. Korobov, *Exponential Sums and their Applications*, Springer, 1992.
* Constantinos Poulias, *Diophantine inequalities of fractional degree*, arXiv:2107.14536 (2021)
  (source licensed under CC BY 4.0).
-/

public section

section FactorMultiplicity

open Finset

namespace PaperLib.Nat

private lemma card_divisors_le_of_dvd {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m) :
    #d.divisors ≤ #m.divisors :=
  card_le_card (Nat.divisors_subset_of_dvd hm hd)

/-- The finite fiber $F_{r,H}(m)$ of $r$-tuples $h : \mathrm{Fin}\,r \to \mathbb{N}$ in
$\{1, \dots, H - 1\}^r$ whose coordinate product $\prod_i h_i$ equals $m$. -/
@[expose] def prodTupleFiber (r H m : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Ico 1 H).filter fun h ↦ (∏ i, h i) = m

/-- Definitional equality for `PaperLib.Nat.prodTupleFiber`. -/
theorem prodTupleFiber_def (r H m : ℕ) :
    prodTupleFiber r H m =
      (Fintype.piFinset fun _ : Fin r ↦ Ico 1 H).filter fun h ↦ (∏ i, h i) = m :=
  rfl

/-- Membership in `PaperLib.Nat.prodTupleFiber r H m` holds if and only if every coordinate lies in
$[1, H)$ and the product of coordinates equals $m$. -/
@[simp, grind =]
theorem mem_prodTupleFiber {r H m : ℕ} {h : Fin r → ℕ} :
    h ∈ prodTupleFiber r H m ↔ (∀ i, 1 ≤ h i ∧ h i < H) ∧ (∏ i, h i) = m := by
  simp [prodTupleFiber_def, Fintype.mem_piFinset, mem_Ico]

example : #(prodTupleFiber 2 3 2) = 2 := by
  decide

private lemma card_prodTupleFiber_one_le (H m : ℕ) : #(prodTupleFiber 1 H m) ≤ 1 := by
  refine card_le_one.mpr fun f hf g hg ↦ ?_
  have hf_eq : f 0 = m := by simpa using (mem_prodTupleFiber.mp hf).2
  have hg_eq : g 0 = m := by simpa using (mem_prodTupleFiber.mp hg).2
  ext i
  rw [Fin.eq_zero i, hf_eq, hg_eq]

private lemma image_consEquiv_symm_prodTupleFiber_subset (r H : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (prodTupleFiber (r + 1) H m).image (Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℕ)).symm ⊆
      m.divisors.biUnion (fun d ↦ ({d} : Finset ℕ) ×ˢ prodTupleFiber r H (m / d)) := by
  intro p hp
  rcases mem_image.mp hp with ⟨h, hh, rfl⟩
  rcases mem_prodTupleFiber.mp hh with ⟨hIco, hprod⟩
  rw [Fin.prod_univ_succ] at hprod
  have hdvd : h 0 ∣ m := ⟨∏ j : Fin r, h j.succ, hprod.symm⟩
  have h0_pos : 0 < h 0 := (hIco 0).1
  rw [mem_biUnion]
  refine ⟨h 0, Nat.mem_divisors.mpr ⟨hdvd, hm⟩, ?_⟩
  rw [Fin.consEquiv_symm_apply, mem_product, mem_singleton, mem_prodTupleFiber]
  exact ⟨rfl, fun j ↦ hIco j.succ, Nat.eq_div_of_mul_eq_right h0_pos.ne' hprod⟩

private lemma card_fiber_succ_le (r H : ℕ) {m : ℕ} (hm : m ≠ 0) :
    #(prodTupleFiber (r + 1) H m) ≤ ∑ d ∈ m.divisors, #(prodTupleFiber r H (m / d)) := by
  let e := (Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℕ)).symm
  rw [← Finset.card_image_of_injective (prodTupleFiber (r + 1) H m) e.injective]
  calc
    #((prodTupleFiber (r + 1) H m).image e) ≤
        #(m.divisors.biUnion (fun d ↦ ({d} : Finset ℕ) ×ˢ prodTupleFiber r H (m / d))) :=
      card_le_card (image_consEquiv_symm_prodTupleFiber_subset r H hm)
    _ ≤ ∑ d ∈ m.divisors, #(({d} : Finset ℕ) ×ˢ prodTupleFiber r H (m / d)) := card_biUnion_le
    _ = ∑ d ∈ m.divisors, #(prodTupleFiber r H (m / d)) := by simp

/-- Sharpened factor-multiplicity bound for $r \ge 1$: for every $H \in \mathbb{N}$ and $m \ge 1$,
the product fiber `PaperLib.Nat.prodTupleFiber r H m` has cardinality at most
$(\#\mathrm{divisors}(m))^{r - 1}$. -/
theorem card_prodTupleFiber_le_card_divisors_pow_pred {r : ℕ} (hr : 1 ≤ r) (H : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    #(prodTupleFiber r H m) ≤ (#m.divisors) ^ (r - 1) := by
  induction r, hr using Nat.le_induction generalizing m with
  | base => simpa using card_prodTupleFiber_one_le H m
  | succ r hr ih =>
    have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
    calc
      #(prodTupleFiber (r + 1) H m) ≤ ∑ d ∈ m.divisors, #(prodTupleFiber r H (m / d)) :=
        card_fiber_succ_le r H hm0
      _ ≤ ∑ _ ∈ m.divisors, (#m.divisors) ^ (r - 1) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdp : 1 ≤ m / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
        exact (ih hdp).trans
          (Nat.pow_le_pow_left (card_divisors_le_of_dvd hm0 (Nat.div_dvd_of_dvd hdvd)) (r - 1))
      _ = (#m.divisors) ^ r := by
        rw [sum_const, smul_eq_mul, ← pow_succ', show r - 1 + 1 = r by omega]

/-- Factor-multiplicity bound for all $r, H \in \mathbb{N}$ and $m \ge 1$: the product fiber
`PaperLib.Nat.prodTupleFiber r H m` has cardinality at most $(\#\mathrm{divisors}(m))^r$. -/
theorem card_prodTupleFiber_le_card_divisors_pow (r H : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    #(prodTupleFiber r H m) ≤ (#m.divisors) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (card_le_univ _).trans_eq (by simp)
  · have h1 : 1 ≤ #m.divisors :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    exact (card_prodTupleFiber_le_card_divisors_pow_pred hr H hm).trans
      (Nat.pow_le_pow_right h1 (by omega))

private lemma mul_prod_mem_Icc_of_mem_piFinset_Ico {r H k : ℕ} (hk : 1 ≤ k) {h : Fin r → ℕ}
    (hh : h ∈ Fintype.piFinset fun _ : Fin r ↦ Ico 1 H) :
    k * (∏ i, h i) ∈ Icc 1 (k * H ^ r) := by
  rw [Fintype.mem_piFinset] at hh
  have h1 : 1 ≤ ∏ i, h i := Finset.one_le_prod fun i _ ↦ (mem_Ico.mp (hh i)).1
  have h2 : (∏ i, h i) ≤ H ^ r :=
    (Finset.prod_le_prod fun i _ ↦ (mem_Ico.mp (hh i)).2.le).trans_eq (by simp)
  exact mem_Icc.mpr ⟨Nat.mul_pos hk h1, Nat.mul_le_mul_left k h2⟩

/-- Sharpened fiberwise sum bound for $r \ge 1$: for $k \ge 1$ and any nonnegative weight
$g : \mathbb{N} \to \mathbb{R}$, $\sum_{h \in [1, H)^r} g(k \prod_i h_i) \le
\sum_{m=1}^{k H^r} (\#\mathrm{divisors}(m))^{r-1} g(m)$. -/
theorem sum_piFinset_Ico_le_sum_Icc_card_divisors_pow_pred {r H k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) :
    (∑ h ∈ Fintype.piFinset (fun _ : Fin r ↦ Ico 1 H), g (k * ∏ i, h i)) ≤
      ∑ m ∈ Icc 1 (k * H ^ r), ((#m.divisors : ℝ) ^ (r - 1)) * g m := by
  let S := Fintype.piFinset (fun _ : Fin r ↦ Ico 1 H)
  have hmaps : ∀ h ∈ S, (∏ i, h i) ∈ Icc 1 (H ^ r) := fun _ hh ↦ by
    simpa using mul_prod_mem_Icc_of_mem_piFinset_Ico le_rfl hh
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib_le : (∑ m' ∈ Icc 1 (H ^ r), ∑ h ∈ S with (∏ i, h i) = m', g (k * ∏ i, h i)) ≤
      ∑ m' ∈ Icc 1 (H ^ r), ((#(k * m').divisors : ℝ) ^ (r - 1)) * g (k * m') := by
    refine sum_le_sum fun m' hm' ↦ ?_
    have hm'1 : 1 ≤ m' := (mem_Icc.mp hm').1
    have hkm0 : k * m' ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hk hm'1)
    have hcongr : (∑ h ∈ S with (∏ i, h i) = m', g (k * ∏ i, h i)) =
        (#(prodTupleFiber r H m') : ℝ) * g (k * m') := by
      have hconst : (∑ h ∈ S with (∏ i, h i) = m', g (k * ∏ i, h i)) =
          ∑ _ ∈ prodTupleFiber r H m', g (k * m') :=
        sum_congr rfl fun _ hh ↦ by rw [(mem_filter.mp hh).2]
      rw [hconst, sum_const, nsmul_eq_mul]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_right ?_ (hg (k * m'))
    exact_mod_cast (card_prodTupleFiber_le_card_divisors_pow_pred hr H hm'1).trans
      (Nat.pow_le_pow_left (card_divisors_le_of_dvd hkm0 (dvd_mul_left m' k)) (r - 1))
  refine hfib_le.trans ?_
  let emb : ℕ ↪ ℕ := ⟨fun m' ↦ k * m', mul_right_injective₀ (Nat.pos_iff_ne_zero.mp hk)⟩
  have hsub : (Icc 1 (H ^ r)).map emb ⊆ Icc 1 (k * H ^ r) := by
    intro m hm
    rcases mem_map.mp hm with ⟨m', hm', rfl⟩
    rcases mem_Icc.mp hm' with ⟨h1, h2⟩
    exact mem_Icc.mpr ⟨Nat.mul_pos hk h1, Nat.mul_le_mul_left k h2⟩
  refine (sum_map (Icc 1 (H ^ r)) emb (fun m ↦ ((#m.divisors : ℝ) ^ (r - 1)) * g m)).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ ?_)
  have := hg m
  positivity

/-- Fiberwise sum bound for all $r, H \in \mathbb{N}$: for $k \ge 1$ and any nonnegative weight
$g : \mathbb{N} \to \mathbb{R}$,
$\sum_{h \in [1, H)^r} g(k \prod_i h_i) \le \sum_{m=1}^{k H^r} (\#\mathrm{divisors}(m))^r g(m)$. -/
theorem sum_piFinset_Ico_le_sum_Icc_card_divisors_pow {r H k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℝ}
    (hg : ∀ m, 0 ≤ g m) :
    (∑ h ∈ Fintype.piFinset (fun _ : Fin r ↦ Ico 1 H), g (k * ∏ i, h i)) ≤
      ∑ m ∈ Icc 1 (k * H ^ r), ((#m.divisors : ℝ) ^ r) * g m := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hlhs : (∑ h ∈ Fintype.piFinset (fun _ : Fin 0 ↦ Ico 1 H), g (k * ∏ i, h i)) =
        1 * g k := by simp
    rw [hlhs]
    have hk_mem : k ∈ Icc 1 (k * 1) := by
      rw [mul_one]
      exact mem_Icc.mpr ⟨hk, le_rfl⟩
    simpa only [pow_zero] using
      (single_le_sum (f := fun m ↦ 1 * g m) (fun m _ ↦ by linarith [hg m]) hk_mem)
  · refine (sum_piFinset_Ico_le_sum_Icc_card_divisors_pow_pred hr hk hg).trans (sum_le_sum ?_)
    intro m hm
    have h1 : (1 : ℝ) ≤ #m.divisors := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by have := (mem_Icc.mp hm).1; omega⟩⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (hg m)

end PaperLib.Nat

end FactorMultiplicity

section ReciprocalFractionalPartSum

open Finset

namespace PaperLib.Real

private lemma sum_Ico_inv_le_one_add_log (q : ℕ) :
    (∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ))) ≤ 1 + Real.log (q : ℝ) := by
  have h : (∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ))) = (harmonic q : ℝ) := by
    rw [harmonic_eq_sum_Icc, Finset.Ico_add_one_right_eq_Icc]
    simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact h.trans_le (harmonic_le_one_add_log q)

private noncomputable def centeredResidue (α : ℝ) (p : ℤ) (q a j : ℕ) : ℕ :=
  ((round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ)))) +
    (j : ℤ) * p) % (q : ℤ)).toNat

private lemma centeredResidue_apply (α : ℝ) (p : ℤ) (q a j : ℕ) :
    centeredResidue α p q a j =
      ((round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ)))) +
        (j : ℤ) * p) % (q : ℤ)).toNat :=
  rfl

private lemma centeredResidue_mem_range {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (a j : ℕ) :
    centeredResidue α p q a j ∈ range q := by
  rw [centeredResidue_apply]
  have hq0 : (0 : ℤ) < q := by omega
  have hlt := Int.emod_lt_of_pos (round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 *
    (α - (p : ℝ) / (q : ℝ)))) + (j : ℤ) * p) hq0
  exact mem_range.mpr ((Int.toNat_lt (Int.emod_nonneg _ hq0.ne')).mpr hlt)

private lemma injOn_centeredResidue (α : ℝ) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (a : ℕ) :
    Set.InjOn (centeredResidue α p q a) (range q : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [mem_coe, mem_range] at hj₁ hj₂
  let k₀ : ℤ := round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ))))
  have hq0 : (0 : ℤ) < q := by omega
  have hmod : (k₀ + (j₁ : ℤ) * p) % (q : ℤ) = (k₀ + (j₂ : ℤ) * p) % (q : ℤ) := by
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (k₀ + (j₁ : ℤ) * p) hq0.ne')
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (k₀ + (j₂ : ℤ) * p) hq0.ne')
    have heq' : ((k₀ + (j₁ : ℤ) * p) % (q : ℤ)).toNat =
        ((k₀ + (j₂ : ℤ) * p) % (q : ℤ)).toNat := by
      simpa only [centeredResidue_apply, k₀] using heq
    omega
  have hdvd_z : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * p := by
    have hsub := Int.ModEq.dvd (Int.ModEq.symm hmod)
    rwa [show (k₀ + (j₁ : ℤ) * p) - (k₀ + (j₂ : ℤ) * p) = ((j₁ : ℤ) - (j₂ : ℤ)) * p by ring]
      at hsub
  have hdvd_diff : q ∣ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs :=
    hcop.symm.dvd_of_dvd_mul_right (by rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd_z)
  rcases Nat.eq_zero_or_pos ((j₁ : ℤ) - (j₂ : ℤ)).natAbs with h0 | hpos
  · omega
  · have := Nat.le_of_dvd hpos hdvd_diff
    omega

private noncomputable def residueExpWeight (N q u : ℕ) : ℝ :=
  if min u (q - u) ≤ 1 then (N : ℝ) else (q : ℝ) / (2 * ((min u (q - u) - 1 : ℕ) : ℝ))

private lemma residueExpWeight_apply (N q u : ℕ) :
    residueExpWeight N q u =
      if min u (q - u) ≤ 1 then (N : ℝ) else (q : ℝ) / (2 * ((min u (q - u) - 1 : ℕ) : ℝ)) :=
  rfl

private lemma residueExpWeight_nonneg (N q u : ℕ) : 0 ≤ residueExpWeight N q u := by
  rw [residueExpWeight_apply]
  split_ifs <;> positivity

private lemma min_mod_le_natAbs_sub_mul (z k : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    min (z % (q : ℤ)).toNat (q - (z % (q : ℤ)).toNat) ≤ (z - (q : ℤ) * k).natAbs := by
  have hq0 : (0 : ℤ) < q := by omega
  have hdiv := Int.mul_ediv_add_emod z (q : ℤ)
  have hnn := Int.emod_nonneg z hq0.ne'
  have hlt := Int.emod_lt_of_pos z hq0
  let m : ℤ := z / (q : ℤ) - k
  rw [show z - (q : ℤ) * k = (q : ℤ) * m + z % (q : ℤ) by dsimp [m]; linarith]
  rcases le_or_gt 0 m with hm | hm
  · have : z % (q : ℤ) ≤ (q : ℤ) * m + z % (q : ℤ) := by nlinarith
    omega
  · have : (q : ℤ) * m + z % (q : ℤ) ≤ z % (q : ℤ) - (q : ℤ) := by nlinarith
    omega

private lemma sub_one_le_mul_norm_add {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (a : ℕ) {j : ℕ} (hj : j < q) :
    ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) - 1 ≤
      (q : ℝ) * ‖(((a + j : ℕ) : ℝ) * α : UnitAddCircle)‖ := by
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let c : ℝ := (a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ))
  let k₀ : ℤ := round ((q : ℝ) * c)
  let z : ℤ := k₀ + (j : ℤ) * p
  let k : ℤ := round (((a + j : ℕ) : ℝ) * α)
  have herr : |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ)| ≤ 1 := by
    have hdecomp : (q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ) = ((q : ℝ) * c - (k₀ : ℝ)) +
        (q : ℝ) * ((j : ℝ) - ((q : ℝ) - 1) / 2) * (α - (p : ℝ) / (q : ℝ)) := by
      dsimp [c, z]
      push_cast
      field_simp
      ring
    have h1 : |(q : ℝ) * c - (k₀ : ℝ)| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * c)
    have hj_abs : |(j : ℝ) - ((q : ℝ) - 1) / 2| ≤ (q : ℝ) / 2 := by
      rw [abs_le]
      have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : |(q : ℝ) * ((j : ℝ) - ((q : ℝ) - 1) / 2) * (α - (p : ℝ) / (q : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hqp]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hj_abs hqp.le) hap (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp)
    rw [hdecomp]
    exact (abs_add_le _ _).trans (by linarith)
  have hmin : ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) ≤
      |(z : ℝ) - (q : ℝ) * (k : ℝ)| := by
    have hnat : ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) ≤
        ((z - (q : ℤ) * k).natAbs : ℝ) := by
      rw [centeredResidue_apply]
      exact Nat.cast_le.mpr (min_mod_le_natAbs_sub_mul z k hq)
    exact hnat.trans_eq (by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast])
  rw [UnitAddCircle.norm_eq]
  have hmul : (q : ℝ) * |((a + j : ℕ) : ℝ) * α - (k : ℝ)| =
      |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)| := by
    calc
      (q : ℝ) * |((a + j : ℕ) : ℝ) * α - (k : ℝ)| =
          |(q : ℝ)| * |((a + j : ℕ) : ℝ) * α - (k : ℝ)| := by rw [abs_of_pos hqp]
      _ = |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)| := by
          rw [← abs_mul]
          congr 1
          ring
  have htri : |(z : ℝ) - (q : ℝ) * (k : ℝ)| ≤ |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ)| +
      |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)| := by
    rw [show (z : ℝ) - (q : ℝ) * (k : ℝ) = -((q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ)) +
      ((q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  linarith

private lemma linearExpBound_le_residueExpWeight {α : ℝ} {p : ℤ} {q N : ℕ} (hq : 1 ≤ q)
    (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (a : ℕ) {j : ℕ} (hj : j < q) :
    Real.linearExpBound N (((a + j : ℕ) : ℝ) * α) ≤
      residueExpWeight N q (centeredResidue α p q a j) := by
  rw [residueExpWeight_apply]
  split_ifs with hle
  · exact Real.linearExpBound_le N _
  · have hlow := sub_one_le_mul_norm_add hq hap a hj
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hm1 : ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) - 1 : ℕ) : ℝ) =
        ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm_pos : (0 : ℝ) < (min (centeredResidue α p q a j)
        (q - centeredResidue α p q a j) - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlow' : ((min (centeredResidue α p q a j)
        (q - centeredResidue α p q a j) - 1 : ℕ) : ℝ) ≤
        (q : ℝ) * ‖(((a + j : ℕ) : ℝ) * α : UnitAddCircle)‖ := by rwa [hm1]
    have hnorm_pos : 0 < ‖(((a + j : ℕ) : ℝ) * α : UnitAddCircle)‖ :=
      pos_of_mul_pos_right (hm_pos.trans_le hlow') hqp.le
    rw [Real.linearExpBound_ne_zero N hnorm_pos.ne']
    exact (min_le_right _ _).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith))

private lemma sum_filter_half_le_harmonic {q : ℕ} (P : ℕ → Prop) [DecidablePred P] (φ : ℕ → ℕ)
    (hinj : Set.InjOn φ ↑((range q).filter P))
    (hmem : ∀ u ∈ (range q).filter P, φ u ∈ Ico 1 (q + 1)) :
    (∑ u ∈ (range q).filter P, (q : ℝ) / (2 * (φ u : ℝ))) ≤
      ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
  have hsub : ((range q).filter P).image φ ⊆ Ico 1 (q + 1) := by
    intro k hk
    rcases mem_image.mp hk with ⟨u, hu, rfl⟩
    exact hmem u hu
  calc
    (∑ u ∈ (range q).filter P, (q : ℝ) / (2 * (φ u : ℝ))) =
        ∑ k ∈ ((range q).filter P).image φ, (q : ℝ) / (2 * (k : ℝ)) :=
      (sum_image (f := fun k : ℕ ↦ (q : ℝ) / (2 * (k : ℝ))) hinj).symm
    _ ≤ ∑ k ∈ Ico 1 (q + 1), (q : ℝ) / (2 * (k : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_range_residueExpWeight_le (N q : ℕ) :
    (∑ u ∈ range q, residueExpWeight N q u) ≤
      3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  rw [← sum_filter_add_sum_filter_not (range q) (fun u ↦ min u (q - u) ≤ 1)]
  have hsmall : (∑ u ∈ (range q).filter (fun u ↦ min u (q - u) ≤ 1), residueExpWeight N q u) ≤
      3 * (N : ℝ) := by
    have hsub : (range q).filter (fun u ↦ min u (q - u) ≤ 1) ⊆ ({0, 1, q - 1} : Finset ℕ) := by
      intro u hu
      rw [mem_filter, mem_range] at hu
      simp only [mem_insert, mem_singleton]
      omega
    have hcard : #((range q).filter (fun u ↦ min u (q - u) ≤ 1)) ≤ 3 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp))))
    have heq : (∑ u ∈ (range q).filter (fun u ↦ min u (q - u) ≤ 1), residueExpWeight N q u) =
        ∑ _ ∈ (range q).filter (fun u ↦ min u (q - u) ≤ 1), (N : ℝ) :=
      sum_congr rfl fun u hu ↦ by
        simp only [residueExpWeight_apply, (mem_filter.mp hu).2, ↓reduceIte]
    rw [heq, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)
  let S := (range q).filter (fun u ↦ ¬ min u (q - u) ≤ 1)
  rw [← sum_filter_add_sum_filter_not S (fun u ↦ 2 * u ≤ q)]
  have hleft : (∑ u ∈ S.filter (fun u ↦ 2 * u ≤ q), residueExpWeight N q u) ≤
      ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
    have heq : (∑ u ∈ S.filter (fun u ↦ 2 * u ≤ q), residueExpWeight N q u) =
        ∑ u ∈ (range q).filter (fun u ↦ ¬ min u (q - u) ≤ 1 ∧ 2 * u ≤ q),
          (q : ℝ) / (2 * ((u - 1 : ℕ) : ℝ)) := by
      rw [filter_filter]
      refine sum_congr rfl fun u hu ↦ ?_
      rw [mem_filter] at hu
      simp only [residueExpWeight_apply, hu.2.1, ↓reduceIte]
      rw [Nat.min_eq_left (by omega)]
    rw [heq]
    refine sum_filter_half_le_harmonic _ (fun u ↦ u - 1)
      (fun u₁ hu₁ u₂ hu₂ (h : u₁ - 1 = u₂ - 1) ↦ by
        simp only [mem_coe, mem_filter] at hu₁ hu₂
        omega)
      (fun u hu ↦ by
        simp only [mem_filter, mem_range, mem_Ico] at hu ⊢
        omega)
  have hright : (∑ u ∈ S.filter (fun u ↦ ¬ 2 * u ≤ q), residueExpWeight N q u) ≤
      ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
    have heq : (∑ u ∈ S.filter (fun u ↦ ¬ 2 * u ≤ q), residueExpWeight N q u) =
        ∑ u ∈ (range q).filter (fun u ↦ ¬ min u (q - u) ≤ 1 ∧ ¬ 2 * u ≤ q),
          (q : ℝ) / (2 * ((q - u - 1 : ℕ) : ℝ)) := by
      rw [filter_filter]
      refine sum_congr rfl fun u hu ↦ ?_
      rw [mem_filter] at hu
      simp only [residueExpWeight_apply, hu.2.1, ↓reduceIte]
      rw [Nat.min_eq_right (by omega)]
    rw [heq]
    refine sum_filter_half_le_harmonic _ (fun u ↦ q - u - 1)
      (fun u₁ hu₁ u₂ hu₂ (h : q - u₁ - 1 = q - u₂ - 1) ↦ by
        simp only [mem_coe, mem_filter, mem_range] at hu₁ hu₂
        omega)
      (fun u hu ↦ by
        simp only [mem_filter, mem_range, mem_Ico] at hu ⊢
        omega)
  have hharm := mul_le_mul_of_nonneg_left (sum_Ico_inv_le_one_add_log q) (Nat.cast_nonneg q)
  linarith

/-- Block reciprocal fractional-part sum bound: if $\alpha \in \mathbb{R}$, $p \in \mathbb{Z}$,
and $q \ge 1$ satisfy $\gcd(|p|, q) = 1$ and $|\alpha - p / q| \le 1 / q^2$, then on every block
$[a, a + q)$ of $q$ consecutive natural numbers,
$\sum_{m=a}^{a+q-1} B(N, m \alpha) \le 3 N + q (1 + \log q)$. -/
theorem sum_Ico_linearExpBound_le {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (a N : ℕ) :
    (∑ m ∈ Ico a (a + q), Real.linearExpBound N ((m : ℝ) * α)) ≤
      3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hshift : (∑ m ∈ Ico a (a + q), Real.linearExpBound N ((m : ℝ) * α)) =
      ∑ j ∈ range q, Real.linearExpBound N (((a + j : ℕ) : ℝ) * α) := by
    have h := Finset.sum_Ico_add (fun m : ℕ ↦ Real.linearExpBound N ((m : ℝ) * α)) 0 q a
    rwa [Nat.zero_add, add_comm q a, Nat.Ico_zero_eq_range, eq_comm] at h
  rw [hshift]
  have hsub : (range q).image (centeredResidue α p q a) ⊆ range q := by
    intro u hu
    rcases mem_image.mp hu with ⟨j, _, rfl⟩
    exact centeredResidue_mem_range hq a j
  calc
    (∑ j ∈ range q, Real.linearExpBound N (((a + j : ℕ) : ℝ) * α)) ≤
        ∑ j ∈ range q, residueExpWeight N q (centeredResidue α p q a j) :=
      sum_le_sum fun j hj ↦ linearExpBound_le_residueExpWeight hq hap a (mem_range.mp hj)
    _ = ∑ u ∈ (range q).image (centeredResidue α p q a), residueExpWeight N q u :=
        (sum_image (injOn_centeredResidue α hq hcop a)).symm
    _ ≤ ∑ u ∈ range q, residueExpWeight N q u :=
        sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ residueExpWeight_nonneg N q u
    _ ≤ 3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_range_residueExpWeight_le N q

/-- Reciprocal fractional-part sum bound over $[1, M]$: if $\alpha \in \mathbb{R}$,
$p \in \mathbb{Z}$, and $q \ge 1$ satisfy $\gcd(|p|, q) = 1$ and $|\alpha - p / q| \le 1 / q^2$,
then for all $M, N \in \mathbb{N}$,
$\sum_{m=1}^M B(N, m \alpha) \le (M / q + 1) (3 N + q (1 + \log q))$. -/
theorem sum_Icc_linearExpBound_le {α : ℝ} {p : ℤ} {q M N : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ m ∈ Icc 1 M, Real.linearExpBound N ((m : ℝ) * α)) ≤
      ((M : ℝ) / (q : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hrange : ∀ K : ℕ, (∑ b ∈ range K, ∑ m ∈ Ico (b * q + 1) (b * q + 1 + q),
      Real.linearExpBound N ((m : ℝ) * α)) =
      ∑ m ∈ Ico 1 (K * q + 1), Real.linearExpBound N ((m : ℝ) * α) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, show K * q + q + 1 = K * q + 1 + q by omega]
      exact sum_Ico_consecutive _ (by omega) (by omega)
  have hsub : Icc 1 M ⊆ Ico 1 ((M / q + 1) * q + 1) := fun m hm ↦ by
    rw [mem_Icc] at hm
    rw [mem_Ico]
    have hlt : M < (M / q + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ M hq
    omega
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hdiv : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
  calc
    (∑ m ∈ Icc 1 M, Real.linearExpBound N ((m : ℝ) * α)) ≤
        ∑ m ∈ Ico 1 ((M / q + 1) * q + 1), Real.linearExpBound N ((m : ℝ) * α) :=
      sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ Real.linearExpBound_nonneg N _
    _ = ∑ b ∈ range (M / q + 1), ∑ m ∈ Ico (b * q + 1) (b * q + 1 + q),
          Real.linearExpBound N ((m : ℝ) * α) := (hrange (M / q + 1)).symm
    _ ≤ ∑ _ ∈ range (M / q + 1), (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        sum_le_sum fun b _ ↦ sum_Ico_linearExpBound_le hq hcop hap (b * q + 1) N
    _ = (((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end PaperLib.Real

end ReciprocalFractionalPartSum

section MontgomeryWeylInequality

open Finset Polynomial

namespace PaperLib.Polynomial

private lemma card_divisors_pow_le_on_Icc {d N k : ℕ} {η : ℝ} (hη : 0 < η)
    (hk : k ≤ N ^ (d - 1)) :
    (#k.divisors : ℝ) ^ (d - 2) ≤
      (Nat.divisorRpowBoundConst η) ^ (d - 2) * (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) := by
  have hk_le : (k : ℝ) ≤ (N : ℝ) ^ (d - 1) := by exact_mod_cast hk
  have hdp := (Nat.divisorRpowBoundConst_pos hη).le
  have hcard : (#k.divisors : ℝ) ≤ Nat.divisorRpowBoundConst η * ((N : ℝ) ^ (d - 1)) ^ η :=
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hη k).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le hη.le) hdp)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard (d - 2)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) ^ (d - 1)) ^ η), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (N : ℝ), ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 2
  push_cast
  ring

private lemma sum_piFinset_linearExpBound_le {α : ℝ} {p : ℤ} {q d N : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {η : ℝ} (hη : 0 < η) :
    (∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
        Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * α)) ≤
      (Nat.divisorRpowBoundConst η) ^ (d - 2) * (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) *
        (((d.factorial : ℝ) * (N : ℝ) ^ (d - 1) / (q : ℝ) + 1) *
          (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  let g : ℕ → ℝ := fun k ↦ Real.linearExpBound N (((d.factorial * k : ℕ) : ℝ) * α)
  have hgn : ∀ k, 0 ≤ g k := fun _ ↦ Real.linearExpBound_nonneg N _
  have hpi : (∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
      Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * α)) ≤
      ∑ k ∈ Icc 1 (N ^ (d - 1)), ((#k.divisors : ℝ) ^ (d - 2)) * g k := by
    have h := PaperLib.Nat.sum_piFinset_Ico_le_sum_Icc_card_divisors_pow_pred (r := d - 1)
      (H := N) (k := 1) (by omega) le_rfl hgn
    simpa [g, show d - 1 - 1 = d - 2 by omega] using h
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ d.factorial * k, mul_right_injective₀ (Nat.factorial_ne_zero d)⟩
  have hsub : (Icc 1 (N ^ (d - 1))).map emb ⊆ Icc 1 (d.factorial * N ^ (d - 1)) := fun m hm ↦ by
    rcases mem_map.mp hm with ⟨k, hk, rfl⟩
    rw [mem_Icc] at hk ⊢
    exact ⟨Nat.mul_pos (Nat.factorial_pos d) hk.1, Nat.mul_le_mul_left _ hk.2⟩
  have hsum_k : (∑ k ∈ Icc 1 (N ^ (d - 1)), g k) ≤
      ∑ m ∈ Icc 1 (d.factorial * N ^ (d - 1)), Real.linearExpBound N ((m : ℝ) * α) :=
    (sum_map (Icc 1 (N ^ (d - 1))) emb (fun m ↦ Real.linearExpBound N ((m : ℝ) * α))).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.linearExpBound_nonneg N _)
  have hsum_m := PaperLib.Real.sum_Icc_linearExpBound_le (M := d.factorial * N ^ (d - 1)) (N := N)
    hq hcop hap
  rw [Nat.cast_mul, Nat.cast_pow] at hsum_m
  have hdp := Nat.divisorRpowBoundConst_pos hη
  refine (hpi.trans (sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (card_divisors_pow_le_on_Icc hη (mem_Icc.mp hk).2) (hgn k))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hsum_k.trans hsum_m) (by positivity)

private lemma rat_factor_le {d N q : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    ((d.factorial : ℝ) * (N : ℝ) ^ (d - 1) / (q : ℝ) + 1) *
        (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      6 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) * (N : ℝ) ^ d *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hfac : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ (d - 1) := by
    simpa using (by exact_mod_cast Nat.pow_le_pow_right hN (by omega : 1 ≤ d - 1) :
      ((N ^ 1 : ℕ) : ℝ) ≤ ((N ^ (d - 1) : ℕ) : ℝ))
  have hexp : (N : ℝ) ^ (d - 1) * (N : ℝ) = (N : ℝ) ^ d := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hs1 : (d.factorial : ℝ) * (N : ℝ) ^ (d - 1) / (q : ℝ) + 1 ≤
      (d.factorial : ℝ) * ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) := by rw [mul_div_assoc]; linarith
  have hs2 : 3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      3 * (1 + Real.log (q : ℝ)) * ((N : ℝ) + (q : ℝ)) := by nlinarith
  have hs3 : ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) * ((N : ℝ) + (q : ℝ)) ≤
      2 * (N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
    have hp1 : ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) * ((N : ℝ) + (q : ℝ)) =
        (N : ℝ) ^ d / (q : ℝ) + (N : ℝ) ^ (d - 1) + (N : ℝ) + (q : ℝ) := by
      rw [← hexp]
      field_simp
      ring
    have hp2 : (N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) =
        (N : ℝ) ^ d / (q : ℝ) + (N : ℝ) ^ (d - 1) + (q : ℝ) := by
      rw [← hexp]
      field_simp
    rw [hp1, mul_assoc, hp2]
    linarith [show 0 ≤ (N : ℝ) ^ d / (q : ℝ) + (q : ℝ) by positivity]
  refine (mul_le_mul hs1 hs2 (by positivity) (by positivity)).trans ?_
  calc
    ((d.factorial : ℝ) * ((N : ℝ) ^ (d - 1) / (q : ℝ) + 1)) *
        (3 * (1 + Real.log (q : ℝ)) * ((N : ℝ) + (q : ℝ))) =
      3 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) *
        (((N : ℝ) ^ (d - 1) / (q : ℝ) + 1) * ((N : ℝ) + (q : ℝ))) := by ring
    _ ≤ 3 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) *
          (2 * (N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left hs3 (by positivity)
    _ = 6 * (d.factorial : ℝ) * (1 + Real.log (q : ℝ)) * (N : ℝ) ^ d *
          (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by ring

/-- Explicit pre-root constant
$2^{2^{d-1}} ((d - 1) + 6 \, d! \, C_{\mathrm{div}}(\eta)^{d-2})$ in the un-rooted Montgomery--Weyl
polynomial exponential sum inequality, expressed using `Nat.divisorRpowBoundConst`. -/
@[expose] noncomputable def weylExplicitConst (d : ℕ) (η : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 ^ (d - 1)) *
    ((d - 1 : ℕ) + 6 * (d.factorial : ℝ) * (Nat.divisorRpowBoundConst η) ^ (d - 2))

/-- Function-level unfolding of `PaperLib.Polynomial.weylExplicitConst` at $d \in \mathbb{N}$. -/
theorem weylExplicitConst_def (d : ℕ) :
    weylExplicitConst d = fun η ↦
      (2 : ℝ) ^ (2 ^ (d - 1)) *
        ((d - 1 : ℕ) + 6 * (d.factorial : ℝ) * (Nat.divisorRpowBoundConst η) ^ (d - 2)) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.weylExplicitConst`. -/
theorem weylExplicitConst_apply (d : ℕ) (η : ℝ) :
    weylExplicitConst d η =
      (2 : ℝ) ^ (2 ^ (d - 1)) *
        ((d - 1 : ℕ) + 6 * (d.factorial : ℝ) * (Nat.divisorRpowBoundConst η) ^ (d - 2)) :=
  rfl

/-- For $d \ge 2$ and $\eta > 0$, `PaperLib.Polynomial.weylExplicitConst d η` is strictly
positive. -/
theorem weylExplicitConst_pos {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    0 < weylExplicitConst d η := by
  rw [weylExplicitConst_apply]
  have hd1 : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hdiv := Nat.divisorRpowBoundConst_pos hη
  positivity

private lemma zero_shift_term_le {d N q : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hq : 1 ≤ q) {η : ℝ}
    (hη : 0 < η) :
    ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1) ≤
      (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) *
        (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) * (1 + Real.log (q : ℝ)) *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
  have h1log : 1 ≤ 1 + Real.log (q : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
  have hr1 : 1 ≤ (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNd : (N : ℝ) ^ (d - 1) = (N : ℝ) ^ d * (1 / (N : ℝ)) := by
    rw [show (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * (N : ℝ) by
      rw [← pow_succ, show d - 1 + 1 = d by omega]]
    field_simp
  have hpow2 : (2 : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ one_le_two (by omega)
  have hbr : 1 / (N : ℝ) ≤ 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d := by
    linarith [show 0 ≤ 1 / (q : ℝ) + (q : ℝ) / (N : ℝ) ^ d by positivity]
  calc
    ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1) =
        ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * ((N : ℝ) ^ d * (1 / (N : ℝ))) * 1 := by
      rw [← hNd, mul_one]
    _ ≤ ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) *
          ((N : ℝ) ^ d * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d)) *
          ((N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hbr (by positivity)) (by positivity) (by positivity))
          (one_le_mul_of_one_le_of_one_le hr1 h1log) zero_le_one (by positivity)
    _ = (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) *
          (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) * (1 + Real.log (q : ℝ)) *
          (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by ring

private lemma mul_pow_two_pow_sub_le {d N : ℕ} (hd : 2 ≤ d) :
    (2 * (N : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d) ≤
      (2 : ℝ) ^ (2 ^ (d - 1)) * (N : ℝ) ^ (2 ^ (d - 1)) := by
  have hd_le : d ≤ 2 ^ (d - 1) := by have := Nat.lt_two_pow_self (n := d - 1); omega
  calc
    (2 * (N : ℝ)) ^ (2 ^ (d - 1) - d) * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d) =
        (2 : ℝ) ^ ((2 ^ (d - 1) - d) + (d - 1)) * (N : ℝ) ^ ((2 ^ (d - 1) - d) + d) := by
      rw [mul_pow, pow_add, pow_add]
      ring
    _ ≤ (2 : ℝ) ^ (2 ^ (d - 1)) * (N : ℝ) ^ (2 ^ (d - 1)) := by
        rw [Nat.sub_add_cancel hd_le]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)

/-- Un-rooted Montgomery--Weyl inequality under rational approximation: for $P \in \mathbb{R}[X]$
of degree at most $d$ ($d \ge 2$), $N \ge 1$, coprime $p / q$ ($q \ge 1$) with
$|P_d - p / q| \le 1 / q^2$, and $\eta > 0$,
$\|\sum_{j=0}^{N-1} e(P(j))\|^{2^{d-1}} \le \mathrm{weylExplicitConst}(d, \eta) N^{2^{d-1}}
N^{(d-1)(d-2)\eta} (1 + \log q) (1 / q + 1 / N + q / N^d)$. -/
theorem norm_sum_stdExp_pow_le_of_rat_approx {P : ℝ[X]} {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hP : P.natDegree ≤ d) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hap : |P.coeff d - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) {η : ℝ} (hη : 0 < η) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ^ (2 ^ (d - 1)) ≤
      weylExplicitConst d η * (N : ℝ) ^ (2 ^ (d - 1)) *
        (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) *
        (1 + Real.log (q : ℝ)) * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
  refine (P.norm_sum_stdExp_pow_le_sharp hd hN hP).trans ?_
  have hsum := sum_piFinset_linearExpBound_le (N := N) hd hq hcop hap hη
  have hrat := rat_factor_le hd hN hq
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hdp := Nat.divisorRpowBoundConst_pos hη
  have hnonzero : (2 : ℝ) ^ (d - 1) * (∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
      Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d)) ≤
      (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d * (6 * (d.factorial : ℝ) *
        (Nat.divisorRpowBoundConst η) ^ (d - 2)) * (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) *
        (1 + Real.log (q : ℝ)) * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) :=
    (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hrat (by positivity)))
      (by positivity)).trans_eq (by ring)
  have hadd := (add_le_add (zero_shift_term_le hd hN hq hη) hnonzero).trans_eq (show
    _ = ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d) * (((d - 1 : ℕ) + 6 * (d.factorial : ℝ) *
      (Nat.divisorRpowBoundConst η) ^ (d - 2)) * (N : ℝ) ^ (((d - 1) * (d - 2) : ℕ) * η) *
      (1 + Real.log (q : ℝ)) * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d)) by ring)
  refine (mul_le_mul_of_nonneg_left hadd (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_pow_two_pow_sub_le (N := N) hd) (by positivity)).trans_eq
    ?_
  rw [weylExplicitConst_apply]
  ring

private lemma one_add_log_le_mul_rpow {q N d : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (hqN : q ≤ N ^ d)
    {θ : ℝ} (hθ : 0 < θ) : 1 + Real.log (q : ℝ) ≤ (1 + (d : ℝ) / θ) * (N : ℝ) ^ θ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_q : Real.log (q : ℝ) ≤ (d : ℝ) * Real.log (N : ℝ) :=
    (Real.log_le_log hqp (by exact_mod_cast hqN : (q : ℝ) ≤ ((N ^ d : ℕ) : ℝ))).trans_eq
      (by rw [Nat.cast_pow, Real.log_pow])
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp θ)
  rw [Real.log_rpow hNp] at h1
  have hlog_N : Real.log (N : ℝ) ≤ (1 / θ) * (N : ℝ) ^ θ :=
    (by field_simp : Real.log (N : ℝ) = (1 / θ) * (θ * Real.log (N : ℝ))).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact (add_le_add (Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) hθ.le)
    (hlog_q.trans (mul_le_mul_of_nonneg_left hlog_N (Nat.cast_nonneg d)))).trans_eq (by ring)

/-- Explicit constant $C_{d, \varepsilon} \ge 1$ in the Montgomery--Weyl polynomial exponential sum
inequality $\|\sum_{j=0}^{N-1} e(P(j))\| \le C_{d, \varepsilon} N^{1 + \varepsilon}
(1 / q + 1 / N + q / N^d)^{2^{-(d-1)}}$. -/
@[expose] noncomputable def weylConst (d : ℕ) (ε : ℝ) : ℝ :=
  let η : ℝ := (2 : ℝ) ^ (d - 1) * ε / (2 * (((d - 1) * (d - 2) : ℕ) : ℝ) + 2)
  let θ : ℝ := (2 : ℝ) ^ (d - 1) * ε / 2
  max 1 ((weylExplicitConst d η * (1 + (d : ℝ) / θ)) ^ (1 / (2 : ℝ) ^ (d - 1)))

/-- Function-level unfolding of `PaperLib.Polynomial.weylConst` at $d \in \mathbb{N}$. -/
theorem weylConst_def (d : ℕ) :
    weylConst d = fun ε ↦
      max 1 ((weylExplicitConst d ((2 : ℝ) ^ (d - 1) * ε /
        (2 * (((d - 1) * (d - 2) : ℕ) : ℝ) + 2)) *
          (1 + (d : ℝ) / ((2 : ℝ) ^ (d - 1) * ε / 2))) ^ (1 / (2 : ℝ) ^ (d - 1))) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.weylConst`. -/
theorem weylConst_apply (d : ℕ) (ε : ℝ) :
    weylConst d ε =
      max 1 ((weylExplicitConst d ((2 : ℝ) ^ (d - 1) * ε /
        (2 * (((d - 1) * (d - 2) : ℕ) : ℝ) + 2)) *
          (1 + (d : ℝ) / ((2 : ℝ) ^ (d - 1) * ε / 2))) ^ (1 / (2 : ℝ) ^ (d - 1))) :=
  rfl

/-- For all $d \in \mathbb{N}$ and $\varepsilon \in \mathbb{R}$,
`1 ≤ PaperLib.Polynomial.weylConst d ε`. -/
theorem one_le_weylConst (d : ℕ) (ε : ℝ) : 1 ≤ weylConst d ε :=
  le_max_left _ _

/-- For all $d \in \mathbb{N}$ and $\varepsilon \in \mathbb{R}$,
`PaperLib.Polynomial.weylConst d ε` is strictly positive. -/
theorem weylConst_pos (d : ℕ) (ε : ℝ) : 0 < weylConst d ε :=
  zero_lt_one.trans_le (one_le_weylConst d ε)

private lemma norm_sum_stdExp_le_of_one_le {P : ℝ[X]} {r N : ℕ} (hN : 1 ≤ N) {ε A δ : ℝ}
    (hε : 0 < ε) (hA : 1 ≤ A) (hδ : 0 ≤ δ) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
      weylConst r ε * (N : ℝ) ^ (1 + ε) * A ^ δ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc := weylConst_pos r ε
  have htriv : ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤ (N : ℝ) :=
    (CircleMethod.norm_sum_stdExp_le_card (Ico (0 : ℤ) N) (fun j : ℤ ↦ P.eval (j : ℝ))).trans_eq
      (by simp [Int.card_Ico])
  have hN_le : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  refine htriv.trans ((by ring : (N : ℝ) = 1 * (N : ℝ) * 1).trans_le ?_)
  exact mul_le_mul (mul_le_mul (one_le_weylConst r ε) hN_le hNp.le hc.le)
    (Real.one_le_rpow hA hδ) zero_le_one (by positivity)

private lemma norm_sum_stdExp_le_weylConst_of_le {P : ℝ[X]} {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hP : P.natDegree ≤ d) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N ^ d)
    (hcop : Nat.Coprime p.natAbs q) (hap : |P.coeff d - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
      weylConst d ε * (N : ℝ) ^ (1 + ε) *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ (d - 1)) := by
  let K : ℕ := 2 ^ (d - 1)
  let δ : ℝ := 1 / (2 : ℝ) ^ (d - 1)
  let η : ℝ := (2 : ℝ) ^ (d - 1) * ε / (2 * (((d - 1) * (d - 2) : ℕ) : ℝ) + 2)
  let θ : ℝ := (2 : ℝ) ^ (d - 1) * ε / 2
  have hKc : (K : ℝ) = (2 : ℝ) ^ (d - 1) := by dsimp [K]; push_cast; rfl
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hηp : 0 < η := by dsimp [η]; positivity
  have hθp : 0 < θ := by dsimp [θ]; positivity
  have hc := weylExplicitConst_pos hd hηp
  have hNr : (N : ℝ) ^ K * (N : ℝ) ^ ((((d - 1) * (d - 2) : ℕ) : ℝ) * η) * (N : ℝ) ^ θ ≤
      ((N : ℝ) ^ (1 + ε)) ^ K := by
    have h1 : (((d - 1) * (d - 2) : ℕ) : ℝ) * η ≤ (2 : ℝ) ^ (d - 1) * ε / 2 := by
      dsimp [η]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1) * ε by positivity,
        Nat.cast_nonneg (α := ℝ) ((d - 1) * (d - 2))]
    rw [← Real.rpow_natCast (N : ℝ) K, ← Real.rpow_add hNp, ← Real.rpow_add hNp,
      ← Real.rpow_natCast ((N : ℝ) ^ (1 + ε)) K, ← Real.rpow_mul hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by rw [hKc]; dsimp [θ]; linarith)
  have hpow := norm_sum_stdExp_pow_le_of_rat_approx hd hN hP hq hcop hap hηp
  have hlog := one_add_log_le_mul_rpow hq hN hqN hθp
  have hcomb : ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ^ K ≤
      (weylExplicitConst d η * (1 + (d : ℝ) / θ)) * ((N : ℝ) ^ (1 + ε)) ^ K *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) := by
    refine hpow.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
      (by positivity)).trans ?_)
    rw [show weylExplicitConst d η * (N : ℝ) ^ K * (N : ℝ) ^ ((((d - 1) * (d - 2) : ℕ) : ℝ) * η) *
        ((1 + (d : ℝ) / θ) * (N : ℝ) ^ θ) *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) =
        (weylExplicitConst d η * (1 + (d : ℝ) / θ)) *
          ((N : ℝ) ^ K * (N : ℝ) ^ ((((d - 1) * (d - 2) : ℕ) : ℝ) * η) * (N : ℝ) ^ θ) *
          (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNr (by positivity)) (by positivity)
  have hKδ : (K : ℝ) * δ = 1 := by
    dsimp [δ]
    rw [hKc]
    exact mul_one_div_cancel (by positivity)
  have hroot := Real.rpow_le_rpow (by positivity) hcomb (by dsimp [δ]; positivity : 0 ≤ δ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hKδ, Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((N : ℝ) ^ (1 + ε)) K, ← Real.rpow_mul (by positivity), hKδ,
    Real.rpow_one] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by rw [weylConst_apply]; exact le_max_right _ _) (by positivity)) (by positivity))

/-- Montgomery--Weyl polynomial exponential sum inequality: for any $P \in \mathbb{R}[X]$ of degree
at most $d$ ($d \ge 2$) and coprime $p / q$ ($q \ge 1$) with $|P_d - p / q| \le 1 / q^2$, for all
$N \ge 1$ and $\varepsilon > 0$,
$\|\sum_{j=0}^{N-1} e(P(j))\| \le \mathrm{weylConst}(d, \varepsilon) N^{1 + \varepsilon}
(1 / q + 1 / N + q / N^d)^{1 / 2^{d-1}}$. -/
theorem norm_sum_stdExp_le_weylConst {P : ℝ[X]} {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hP : P.natDegree ≤ d) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hap : |P.coeff d - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
      weylConst d ε * (N : ℝ) ^ (1 + ε) *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ (d - 1)) := by
  rcases le_or_gt q (N ^ d) with hqN | hNq
  · exact norm_sum_stdExp_le_weylConst_of_le hd hN hP hq hqN hcop hap hε
  · have hbr1 : 1 ≤ 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d := by
      have h1 : 1 ≤ (q : ℝ) / (N : ℝ) ^ d :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hNq.le)
      linarith [show 0 ≤ 1 / (q : ℝ) + 1 / (N : ℝ) by positivity]
    exact norm_sum_stdExp_le_of_one_le hN hε hbr1 (by positivity)

/-- Existential form of the Montgomery--Weyl inequality: for every $d \ge 2$ and $\varepsilon > 0$,
there exists $C > 0$ such that for every $P \in \mathbb{R}[X]$ of degree at most $d$, every coprime
$p / q$ ($q \ge 1$) with $|P_d - p / q| \le 1 / q^2$, and every $N \ge 1$,
$\|\sum_{j=0}^{N-1} e(P(j))\| \le C N^{1 + \varepsilon} (1 / q + 1 / N + q / N^d)^{1 / 2^{d-1}}$. -/
theorem exists_pos_norm_sum_stdExp_le_of_rat_approx {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      |P.coeff d - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 → ∀ N : ℕ, 1 ≤ N →
      ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
        C * (N : ℝ) ^ (1 + ε) *
          (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ (d - 1)) :=
  ⟨weylConst d ε, weylConst_pos d ε, fun _ hP _ _ hq hcop hap _ hN ↦
    norm_sum_stdExp_le_weylConst hd hN hP hq hcop hap hε⟩

/-- Uniform-exponent Montgomery--Weyl inequality for a polynomial $P \in \mathbb{R}[X]$ of degree
at most $r$ with $2 \le r \le d$: under coprime rational approximation
$|P_r - p / q| \le 1 / q^2$ ($q \ge 1$),
$\|\sum_{j=0}^{N-1} e(P(j))\| \le \mathrm{weylConst}(r, \varepsilon) N^{1 + \varepsilon}
(1 / q + 1 / N + q / N^r)^{1 / 2^{d-1}}$. -/
theorem norm_sum_stdExp_le_of_natDegree_le {P : ℝ[X]} {r d N : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d)
    (hN : 1 ≤ N) (hP : P.natDegree ≤ r) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |P.coeff r - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
      weylConst r ε * (N : ℝ) ^ (1 + ε) *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ r) ^ (1 / (2 : ℝ) ^ (d - 1)) := by
  let x : ℝ := 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ r
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hc := weylConst_pos r ε
  have hx_pos : 0 < x := by dsimp [x]; positivity
  rcases le_or_gt x 1 with hx1 | hx1
  · refine (norm_sum_stdExp_le_weylConst hr hN hP hq hcop hap hε).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
  · exact norm_sum_stdExp_le_of_one_le hN hε hx1.le (by positivity)

/-- Textbook minor-arc Montgomery--Weyl bound for $q \in [Q_1, Q_2]$: if $P \in \mathbb{R}[X]$
has degree at most $r \in \{2, \dots, d\}$ and coprime $|P_r - p / q| \le 1 / q^2$ satisfies
$Q_1 \le q \le Q_2$ with $Q_1 > 0$ and $q \ge 1$, then for $N \ge 1$ and $\varepsilon > 0$,
$\|\sum_{j=0}^{N-1} e(P(j))\| \le \mathrm{weylConst}(r, \varepsilon) N^{1 + \varepsilon}
(1 / Q_1 + 1 / N + Q_2 / N^r)^{1 / 2^{d-1}}$. -/
theorem norm_sum_stdExp_le_of_mem_Icc {P : ℝ[X]} {r d N : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d)
    (hN : 1 ≤ N) (hP : P.natDegree ≤ r) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |P.coeff r - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) (hql : Q₁ ≤ (q : ℝ)) (hqh : (q : ℝ) ≤ Q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
      weylConst r ε * (N : ℝ) ^ (1 + ε) *
        (1 / Q₁ + 1 / (N : ℝ) + Q₂ / (N : ℝ) ^ r) ^ (1 / (2 : ℝ) ^ (d - 1)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hbr : 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ r ≤
      1 / Q₁ + 1 / (N : ℝ) + Q₂ / (N : ℝ) ^ r := by
    have h1 : 1 / (q : ℝ) ≤ 1 / Q₁ := one_div_le_one_div_of_le hQ₁ hql
    have h2 : (q : ℝ) / (N : ℝ) ^ r ≤ Q₂ / (N : ℝ) ^ r :=
      div_le_div_of_nonneg_right hqh (by positivity)
    linarith
  have hrp : (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ r) ^ (1 / (2 : ℝ) ^ (d - 1)) ≤
      (1 / Q₁ + 1 / (N : ℝ) + Q₂ / (N : ℝ) ^ r) ^ (1 / (2 : ℝ) ^ (d - 1)) :=
    Real.rpow_le_rpow (by positivity) hbr (by positivity)
  have hc := weylConst_pos r ε
  exact (norm_sum_stdExp_le_of_natDegree_le hr hrd hN hP hq hcop hap hε).trans
    (mul_le_mul_of_nonneg_left hrp (by positivity))

/-- Standard power-saving Montgomery--Weyl inequality on $N \le q \le N^{r - 1}$: for
$P \in \mathbb{R}[X]$ of degree at most $r \in \{2, \dots, d\}$, coprime
$|P_r - p / q| \le 1 / q^2$, $N \ge 1$, and $\varepsilon > 0$,
$\|\sum_{j=0}^{N-1} e(P(j))\| \le \mathrm{weylConst}(r, \varepsilon)
3^{1 / 2^{d-1}} N^{1 - 1 / 2^{d-1} + \varepsilon}$. -/
theorem norm_sum_stdExp_le_of_le_pow_sub_one {P : ℝ[X]} {r d N : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d)
    (hN : 1 ≤ N) (hP : P.natDegree ≤ r) {p : ℤ} {q : ℕ} (hcop : Nat.Coprime p.natAbs q)
    (hap : |P.coeff r - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hql : N ≤ q) (hqh : q ≤ N ^ (r - 1)) {ε : ℝ} (hε : 0 < ε) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ≤
      weylConst r ε * (3 : ℝ) ^ (1 / (2 : ℝ) ^ (d - 1)) *
        (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (d - 1) + ε) := by
  let δ : ℝ := 1 / (2 : ℝ) ^ (d - 1)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq : 1 ≤ q := hN.trans hql
  have hq_hi : (q : ℝ) ≤ (N : ℝ) ^ (r - 1) := by exact_mod_cast hqh
  have hstep := norm_sum_stdExp_le_of_mem_Icc hr hrd hN hP hq hcop hap hNp
    (by exact_mod_cast hql) hq_hi hε
  have hbr : 1 / (N : ℝ) + 1 / (N : ℝ) + (N : ℝ) ^ (r - 1) / (N : ℝ) ^ r =
      (3 : ℝ) * (1 / (N : ℝ)) := by
    have hexp : (N : ℝ) ^ r = (N : ℝ) ^ (r - 1) * (N : ℝ) := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    rw [hexp]
    field_simp
    ring
  rw [hbr, Real.mul_rpow (by positivity) (by positivity), one_div (N : ℝ), Real.inv_rpow hNp.le,
    ← Real.rpow_neg hNp.le] at hstep
  refine hstep.trans_eq ?_
  calc
    weylConst r ε * (N : ℝ) ^ (1 + ε) * ((3 : ℝ) ^ δ * (N : ℝ) ^ (-δ)) =
        weylConst r ε * (3 : ℝ) ^ δ * ((N : ℝ) ^ (1 + ε) * (N : ℝ) ^ (-δ)) := by ring
    _ = weylConst r ε * (3 : ℝ) ^ δ * (N : ℝ) ^ (1 - δ + ε) := by
        rw [← Real.rpow_add hNp, show 1 + ε + -δ = 1 - δ + ε by ring]

end PaperLib.Polynomial

end MontgomeryWeylInequality
