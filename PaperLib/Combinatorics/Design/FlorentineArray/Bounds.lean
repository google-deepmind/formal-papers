module

public import PaperLib.Combinatorics.Design.FlorentineArray.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Extremal Row Bounds for Circular and Non-Circular Florentine Arrays

Upper and lower bounds on the maximum row counts $F_c(n)$
(`PaperLib.FlorentineArray.circularFlorentineMaxRows`) and $F(n)$
(`PaperLib.FlorentineArray.florentineMaxRows`) of circular and non-circular Florentine arrays:

1. **Order-one normalizations**:
   - `PaperLib.FlorentineArray.one_le_circularFlorentineMaxRows`,
     `PaperLib.FlorentineArray.circularFlorentineMaxRows_one`,
     `PaperLib.FlorentineArray.florentineMaxRows_one`:
     exact order-`1` normalizations and non-emptiness for every `n : ℕ`.
2. **Circular Florentine bounds**:
   - `PaperLib.FlorentineArray.circularFlorentineMaxRows_eq_one_of_even`: $F_c(n) = 1$ whenever
     $n \ge 2$ is even, via bijectivity of $c \mapsto q_0^{-1}(q_1(c)) - c$ on
     $\mathbb{Z}/n\mathbb{Z}$ and the non-zero sum
     $\sum_{x \in \mathbb{Z}/2k\mathbb{Z}} x = k \neq 0$.
   - `PaperLib.FlorentineArray.circularFlorentineMaxRows_le_sub_one`,
     `PaperLib.FlorentineArray.minFac_sub_one_le_circularFlorentineMaxRows`,
     `PaperLib.FlorentineArray.circularFlorentineMaxRows_eq_sub_one_of_prime`:
     $p - 1 \le F_c(n) \le n - 1$ for $n \ge 2$ with smallest prime factor $p$, and
     $F_c(p) = p - 1$ for prime $p$.
3. **Non-circular Florentine bounds**:
   - `PaperLib.FlorentineArray.florentineMaxRows_le`: $F(n) \le n$ for all $n \ge 1$ via
     adjacent-pair injection into off-diagonal symbol pairs.
   - `PaperLib.FlorentineArray.circularFlorentineMaxRows_succ_le_florentineMaxRows`:
     $F_c(n + 1) \le F(n)$ for all $n$ by cyclically reading off the $n$ symbols following symbol
     $n$ in each row.
   - `PaperLib.FlorentineArray.minFac_sub_one_le_florentineMaxRows`,
     `PaperLib.FlorentineArray.minFac_sub_one_le_florentineMaxRows_pred`,
     `PaperLib.FlorentineArray.sub_one_le_florentineMaxRows_of_prime`,
     `PaperLib.FlorentineArray.florentineMaxRows_pred_eq_of_prime`: prime-factor lower bounds and
     $F(p - 1) = p - 1$ for prime $p$.

## Main results

* `PaperLib.FlorentineArray.one_le_circularFlorentineMaxRows`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_one`,
  `PaperLib.FlorentineArray.florentineMaxRows_one`:
  base-case row counts.
* `PaperLib.FlorentineArray.circularFlorentineMaxRows_eq_one_of_even`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_le_sub_one`,
  `PaperLib.FlorentineArray.minFac_sub_one_le_circularFlorentineMaxRows`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_eq_sub_one_of_prime`:
  Song's circular Florentine row bounds.
* `PaperLib.FlorentineArray.florentineMaxRows_le`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_succ_le_florentineMaxRows`,
  `PaperLib.FlorentineArray.minFac_sub_one_le_florentineMaxRows`,
  `PaperLib.FlorentineArray.minFac_sub_one_le_florentineMaxRows_pred`,
  `PaperLib.FlorentineArray.sub_one_le_florentineMaxRows_of_prime`,
  `PaperLib.FlorentineArray.florentineMaxRows_pred_eq_of_prime`:
  Taylor's non-circular Florentine row bounds.

## References

* H.-Y. Song, *The existence of circular Florentine arrays*, Computers & Mathematics with
  Applications (2000). doi:10.1016/s0898-1221(00)00104-8
* H. Taylor, *Florentine rows or left-right shifted permutation matrices with cross-correlation
  values ≤ 1*, Discrete Mathematics (1991). doi:10.1016/0012-365x(91)90259-5
* T. Etzion, S. W. Golomb, and H. Taylor, *Tuscan-$K$ squares*, Advances in Applied Mathematics
  **10** (1989), 164–174. doi:10.1016/0196-8858(89)90009-2
* C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman
  and Hall/CRC, Boca Raton, FL, 2006. doi:10.1201/9781420010541
* Dan Zhang, Staal A. Vinterbo, *A New Family of Perfect Polyphase Sequences with Low
  Cross-Correlation*, arXiv:2308.04837 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.FlorentineArray

/-! ### Base Cases and Single-Row Construction -/

section BaseCases

/-- For every `n : ℕ`, the single-row identity array gives `1 ≤ circularFlorentineMaxRows n`. -/
theorem one_le_circularFlorentineMaxRows (n : ℕ) :
    1 ≤ circularFlorentineMaxRows n := by
  let C : Fin 1 → Fin n → Fin n := fun _ c ↦ c
  have hC : IsCircularFlorentineArray C := by
    rw [isCircularFlorentineArray_def, isCircularTuscanArray_def]
    refine ⟨fun _ ↦ Function.bijective_id, fun i₁ i₂ _ _ _ _ _ _ _ ↦ Subsingleton.elim i₁ i₂⟩
  exact le_circularFlorentineMaxRows (Fintype.card_fin n) hC (fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂)

/-- `circularFlorentineMaxRows 1 = 1`. -/
@[simp]
theorem circularFlorentineMaxRows_one : circularFlorentineMaxRows 1 = 1 := by
  refine le_antisymm ?_ (one_le_circularFlorentineMaxRows 1)
  refine circularFlorentineMaxRows_le_of_forall fun m C _ hCinj ↦ ?_
  simpa using Fintype.card_le_of_injective C hCinj

/-- `florentineMaxRows 1 = 1`. -/
@[simp]
theorem florentineMaxRows_one : florentineMaxRows 1 = 1 := by
  refine le_antisymm ?_ ?_
  · refine florentineMaxRows_le_of_forall fun m C _ hCinj ↦ ?_
    simpa using Fintype.card_le_of_injective C hCinj
  · calc 1 = circularFlorentineMaxRows 1 := circularFlorentineMaxRows_one.symm
      _ ≤ florentineMaxRows 1 := circularFlorentineMaxRows_le_florentineMaxRows 1

end BaseCases

/-! ### Circular Florentine Row Bounds -/

section CircularBounds

private lemma sum_univ_zmod_even_ne_zero {k : ℕ} [NeZero (2 * k)] (hk : 1 ≤ k) :
    (∑ x : ZMod (2 * k), x) ≠ 0 := by
  intro hsum
  have h1 : (∑ x : ZMod (2 * k), x) = ∑ c : Fin (2 * k), (c.val : ZMod (2 * k)) := by
    refine Fintype.sum_equiv (zmodEquivFin (2 * k)) _ _ fun x ↦ ?_
    simp
  have h2 : (∑ c : Fin (2 * k), (c.val : ZMod (2 * k))) =
      ((∑ i ∈ Finset.range (2 * k), i : ℕ) : ZMod (2 * k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ZMod (2 * k))), Nat.cast_sum]
  have hid : ∑ i ∈ Finset.range (2 * k), i = k * (2 * k - 1) := by
    rw [Finset.sum_range_id]
    have hmul : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ two_pos]
  rw [h1, h2, hid] at hsum
  have hk_add : k * (2 * k - 1) + k = (2 * k) * k := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    calc k * (2 * k - 1) + k
        = k * (2 * k - 1 + 1) := by ring
      _ = k * (2 * k) := by rw [hsub]
      _ = (2 * k) * k := by ring
  have hk0 : (k : ZMod (2 * k)) = 0 := by
    have hcast : ((k * (2 * k - 1) + k : ℕ) : ZMod (2 * k)) =
        (((2 * k) * k : ℕ) : ZMod (2 * k)) := congrArg Nat.cast hk_add
    have h2k : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
    push_cast at hsum hcast h2k
    rw [hsum, zero_add, h2k, zero_mul] at hcast
    exact hcast
  have hdvd : 2 * k ∣ k := (ZMod.natCast_eq_zero_iff k (2 * k)).mp hk0
  have hle : 2 * k ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma circular_even_rows_le_one {m k : ℕ} (hk : 1 ≤ k)
    (C : Fin m → Fin (2 * k) → Fin (2 * k)) (hC : IsCircularFlorentineArray C) : m ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ m := by omega
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [isCircularFlorentineArray_def, isCircularTuscanArray_def] at hC
  let e : Fin (2 * k) ≃ ZMod (2 * k) := (zmodEquivFin (2 * k)).symm
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by
    have hv : (0 : ℕ) = 1 := Fin.ext_iff.mp h
    omega
  let q₀ : ZMod (2 * k) → ZMod (2 * k) := fun c ↦ e (C i₀ (zmodEquivFin (2 * k) c))
  let q₁ : ZMod (2 * k) → ZMod (2 * k) := fun c ↦ e (C i₁ (zmodEquivFin (2 * k) c))
  have hq₀ : Function.Bijective q₀ :=
    e.bijective.comp ((hC.1 i₀).comp (zmodEquivFin (2 * k)).bijective)
  have hq₁ : Function.Bijective q₁ :=
    e.bijective.comp ((hC.1 i₁).comp (zmodEquivFin (2 * k)).bijective)
  let e₀ : Equiv.Perm (ZMod (2 * k)) := Equiv.ofBijective q₀ hq₀
  let e₁ : Equiv.Perm (ZMod (2 * k)) := Equiv.ofBijective q₁ hq₁
  let f : ZMod (2 * k) → ZMod (2 * k) := fun c ↦ e₀.symm (e₁ c) - c
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hfc
    by_contra hc_ne
    have hdiff_ne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc_ne)
    set t : ℕ := (c₂ - c₁).val
    have ht_pos : 1 ≤ t := by
      by_contra ht0
      have htz : (c₂ - c₁).val = 0 := by omega
      exact hdiff_ne (ZMod.val_injective (2 * k) (by simpa using htz))
    have ht_le : t ≤ 2 * k - 1 := by
      have hlt : (c₂ - c₁).val < 2 * k := ZMod.val_lt _
      omega
    have hc₂_eq : c₁ + (t : ZMod (2 * k)) = c₂ := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    set d₁ : ZMod (2 * k) := e₀.symm (e₁ c₁)
    set d₂ : ZMod (2 * k) := e₀.symm (e₁ c₂)
    have hd₂_eq : d₁ + (t : ZMod (2 * k)) = d₂ := by
      have h1 : d₁ - c₁ = d₂ - c₂ := hfc
      calc d₁ + (t : ZMod (2 * k))
          = d₁ + (c₂ - c₁) := by rw [ZMod.natCast_zmod_val]
        _ = (d₁ - c₁) + c₂ := by ring
        _ = (d₂ - c₂) + c₂ := by rw [h1]
        _ = d₂ := sub_add_cancel d₂ c₂
    have hval_d : (d₁.val + t) % (2 * k) = d₂.val := by
      have hmod : (((d₁.val + t) % (2 * k) : ℕ) : ZMod (2 * k)) = d₂ := by
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_zmod_val, hd₂_eq]
      rw [← hmod, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
    have hval_c : (c₁.val + t) % (2 * k) = c₂.val := by
      have hmod : (((c₁.val + t) % (2 * k) : ℕ) : ZMod (2 * k)) = c₂ := by
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_zmod_val, hc₂_eq]
      rw [← hmod, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
    have hfin_d : (⟨(d₁.val + t) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
        zmodEquivFin (2 * k) d₂ := by
      ext; simp [hval_d]
    have hfin_c : (⟨(c₁.val + t) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
        zmodEquivFin (2 * k) c₂ := by
      ext; simp [hval_c]
    have hcol0 : C i₀ (zmodEquivFin (2 * k) d₁) = C i₁ (zmodEquivFin (2 * k) c₁) := by
      apply e.injective
      change e₀ (e₀.symm (e₁ c₁)) = e₁ c₁
      simp
    have hcol1 : C i₀ ⟨(d₁.val + t) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
        C i₁ ⟨(c₁.val + t) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      rw [hfin_d, hfin_c]
      apply e.injective
      change e₀ (e₀.symm (e₁ c₂)) = e₁ c₂
      simp
    have hstep_d : (⟨((zmodEquivFin (2 * k) d₁).val + t) % (2 * k),
        Nat.mod_lt _ (Fin.pos (zmodEquivFin (2 * k) d₁))⟩ : Fin (2 * k)) =
        ⟨(d₁.val + t) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp
    have hstep_c : (⟨((zmodEquivFin (2 * k) c₁).val + t) % (2 * k),
        Nat.mod_lt _ (Fin.pos (zmodEquivFin (2 * k) c₁))⟩ : Fin (2 * k)) =
        ⟨(c₁.val + t) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp
    rw [← hstep_d, ← hstep_c] at hcol1
    exact hi01 (hC.2 ht_pos ht_le hcol0 hcol1)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let ef : Equiv.Perm (ZMod (2 * k)) := Equiv.ofBijective f hf_bij
  have hsum_comp : (∑ c : ZMod (2 * k), e₀.symm (e₁ c)) = ∑ x : ZMod (2 * k), x :=
    Equiv.sum_comp (e₁.trans e₀.symm) (fun x : ZMod (2 * k) ↦ x)
  have hsum_zero : (∑ x : ZMod (2 * k), x) = 0 := by
    calc (∑ x : ZMod (2 * k), x)
        = ∑ c : ZMod (2 * k), ef c := (Equiv.sum_comp ef (fun x ↦ x)).symm
      _ = ∑ c : ZMod (2 * k), (e₀.symm (e₁ c) - c) := rfl
      _ = (∑ c : ZMod (2 * k), e₀.symm (e₁ c)) - ∑ c : ZMod (2 * k), c :=
          Finset.sum_sub_distrib _ _
      _ = (∑ x : ZMod (2 * k), x) - ∑ c : ZMod (2 * k), c := by rw [hsum_comp]
      _ = 0 := sub_self _
  exact sum_univ_zmod_even_ne_zero hk hsum_zero

/-- For every even integer `n ≥ 2`, `circularFlorentineMaxRows n = 1` (`F_c(n) = 1`): no circular
Florentine array of even order `n ≥ 2` has two or more rows. -/
theorem circularFlorentineMaxRows_eq_one_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    circularFlorentineMaxRows n = 1 := by
  refine le_antisymm ?_ (one_le_circularFlorentineMaxRows (by omega))
  refine circularFlorentineMaxRows_le_of_forall fun m C hC _ ↦ ?_
  obtain ⟨k, hk_eq⟩ := even_iff_two_dvd.mp heven
  subst hk_eq
  exact circular_even_rows_le_one (by omega) C hC

/-- Upper bound on circular Florentine row counts: for every `n ≥ 2`,
`circularFlorentineMaxRows n ≤ n - 1` (`F_c(n) ≤ n - 1`). -/
theorem circularFlorentineMaxRows_le_sub_one {n : ℕ} (hn : 2 ≤ n) :
    circularFlorentineMaxRows n ≤ n - 1 := by
  refine circularFlorentineMaxRows_le_of_forall fun m C hC _ ↦ ?_
  rw [isCircularFlorentineArray_def, isCircularTuscanArray_def] at hC
  let z0 : Fin n := ⟨0, by omega⟩
  choose col0 hcol0 using fun i : Fin m ↦ (hC.1 i).surjective z0
  let nextSym : Fin m → {b : Fin n // b ≠ z0} := fun i ↦
    ⟨C i ⟨((col0 i).val + 1) % n, Nat.mod_lt _ (by omega)⟩, by
      intro hb
      have hidx : (⟨((col0 i).val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = col0 i :=
        (hC.1 i).injective (hb.trans (hcol0 i).symm)
      have hval : ((col0 i).val + 1) % n = (col0 i).val := Fin.ext_iff.mp hidx
      rcases lt_or_ge ((col0 i).val + 1) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · have hle : (col0 i).val + 1 = n := by omega
        rw [hle, Nat.mod_self] at hval
        omega⟩
  have hinj : Function.Injective nextSym := by
    intro i₁ i₂ h
    have hb : C i₁ ⟨((col0 i₁).val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        C i₂ ⟨((col0 i₂).val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Subtype.ext_iff.mp h
    exact hC.2 le_rfl (by omega) ((hcol0 i₁).trans (hcol0 i₂).symm) hb
  have hcard : Fintype.card (Fin m) ≤ Fintype.card {b : Fin n // b ≠ z0} :=
    Fintype.card_le_of_injective nextSym hinj
  simpa [Fintype.card_subtype_compl] using hcard

/-- Prime-factor lower bound on circular Florentine row counts: for `n ≥ 2` with smallest prime
factor `p = n.minFac`, `p - 1 ≤ circularFlorentineMaxRows n` (`p - 1 ≤ F_c(n)`). -/
theorem minFac_sub_one_le_circularFlorentineMaxRows {n : ℕ} (hn : 2 ≤ n) :
    n.minFac - 1 ≤ circularFlorentineMaxRows n := by
  have : NeZero n := ⟨by omega⟩
  set p : ℕ := n.minFac
  let C : Fin (p - 1) → Fin n → ZMod n :=
    fun i j ↦ (((i.val + 1 : ℕ) : ZMod n)) * (j.val : ZMod n)
  have hcop : ∀ i : Fin (p - 1), Nat.Coprime (i.val + 1) n := by
    intro i
    have hi_ne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have hi_lt : i.val + 1 < p := by omega
    exact (Nat.coprime_of_lt_minFac hi_ne hi_lt).symm
  have hC : IsCircularFlorentineArray C := by
    rw [isCircularFlorentineArray_def, isCircularTuscanArray_def]
    refine ⟨fun i ↦ ?_, fun i₁ i₂ c₁ c₂ t ht₁ ht₂ ha hb ↦ ?_⟩
    · rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun j₁ j₂ hj ↦ ?_, by simp⟩
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (i.val + 1) n).mpr (hcop i)
      have hj' : (u : ZMod n) * (j₁.val : ZMod n) = (u : ZMod n) * (j₂.val : ZMod n) := by
        simpa [C, hu] using hj
      have hj_cast : (j₁.val : ZMod n) = (j₂.val : ZMod n) := by
        calc (j₁.val : ZMod n)
            = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * (j₁.val : ZMod n)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * (j₂.val : ZMod n)) := by
              rw [hj']
          _ = (j₂.val : ZMod n) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
      have h1 : ((j₁.val : ZMod n)).val = j₁.val := ZMod.val_cast_of_lt j₁.isLt
      have h2 : ((j₂.val : ZMod n)).val = j₂.val := ZMod.val_cast_of_lt j₂.isLt
      exact Fin.ext (by rw [← h1, ← h2, hj_cast])
    · have hsub : C i₁ ⟨(c₁.val + t) % n, Nat.mod_lt _ (by omega)⟩ - C i₁ c₁ =
          C i₂ ⟨(c₂.val + t) % n, Nat.mod_lt _ (by omega)⟩ - C i₂ c₂ := by
        rw [ha, hb]
      have hrow_diff : ∀ (i : Fin (p - 1)) (c : Fin n),
          C i ⟨(c.val + t) % n, Nat.mod_lt _ (by omega)⟩ - C i c =
            (((i.val + 1 : ℕ) : ZMod n)) * (t : ZMod n) := by
        intro i c
        simp only [C]
        rw [ZMod.natCast_mod]
        push_cast
        ring
      rw [hrow_diff i₁ c₁, hrow_diff i₂ c₂] at hsub
      by_contra hi_ne
      suffices hlt : ∀ {a b : Fin (p - 1)}, a.val < b.val →
          (((a.val + 1 : ℕ) : ZMod n)) * (t : ZMod n) =
            (((b.val + 1 : ℕ) : ZMod n)) * (t : ZMod n) → False by
        rcases lt_or_gt_of_ne (fun hv ↦ hi_ne (Fin.ext hv)) with h | h
        · exact hlt h hsub
        · exact hlt h hsub.symm
      intro a b hab heq_ab
      set d : ℕ := b.val - a.val
      have hd_ne : d ≠ 0 := by omega
      have hd_lt : d < p := by omega
      have hcop_d : Nat.Coprime d n := (Nat.coprime_of_lt_minFac hd_ne hd_lt).symm
      have hadd_b : a.val + 1 + d = b.val + 1 := by omega
      have hzero_mul : (d : ZMod n) * (t : ZMod n) = 0 := by
        have hcast : (((a.val + 1 + d : ℕ) : ZMod n)) * (t : ZMod n) =
            (((b.val + 1 : ℕ) : ZMod n)) * (t : ZMod n) := by
          rw [hadd_b]
        push_cast at hcast heq_ab
        linear_combination hcast - heq_ab
      have hzero : ((d * t : ℕ) : ZMod n) = 0 := by
        push_cast
        exact hzero_mul
      have hdvd_mul : n ∣ d * t := (ZMod.natCast_eq_zero_iff (d * t) n).mp hzero
      have hdvd_t : n ∣ t := hcop_d.symm.dvd_of_dvd_mul_left hdvd_mul
      have hle_t : n ≤ t := Nat.le_of_dvd (by omega) hdvd_t
      omega
  exact le_circularFlorentineMaxRows (ZMod.card n) hC (hC.injective_rows hn)

/-- Exact circular Florentine row count of prime order: when `p` is prime,
`circularFlorentineMaxRows p = p - 1` (`F_c(p) = p - 1`). -/
theorem circularFlorentineMaxRows_eq_sub_one_of_prime {p : ℕ} (hp : Nat.Prime p) :
    circularFlorentineMaxRows p = p - 1 := by
  refine le_antisymm (circularFlorentineMaxRows_le_sub_one hp.two_le) ?_
  simpa [hp.minFac_eq] using minFac_sub_one_le_circularFlorentineMaxRows hp.two_le

end CircularBounds

/-! ### Non-Circular Florentine Row Bounds -/

section NonCircularBounds

/-- General upper bound on Florentine row counts: for every positive integer `n ≥ 1`,
`florentineMaxRows n ≤ n` (`F(n) ≤ n`). -/
theorem florentineMaxRows_le {n : ℕ} (hn : 1 ≤ n) : florentineMaxRows n ≤ n := by
  by_cases hn1 : n = 1
  · subst hn1
    simp
  have hn2 : 2 ≤ n := by omega
  refine florentineMaxRows_le_of_forall fun m C hC _ ↦ ?_
  rw [isFlorentineArray_iff] at hC
  let offDiag : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  let adjPair : Fin m × Fin (n - 1) → Fin n × Fin n := fun ⟨i, k⟩ ↦
    (C i ⟨k.val, by omega⟩, C i ⟨k.val + 1, by omega⟩)
  have hadj_mem : ∀ x, adjPair x ∈ offDiag := by
    rintro ⟨i, k⟩
    simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, adjPair]
    intro heq
    have hfin : (⟨k.val, by omega⟩ : Fin n) = ⟨k.val + 1, by omega⟩ := (hC.1 i).injective heq
    have hval : k.val = k.val + 1 := congrArg (fun x : Fin n ↦ x.val) hfin
    omega
  have hadj_inj : Function.Injective adjPair := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have h1lt0 : k₁.val < n := by omega
    have h2lt0 : k₂.val < n := by omega
    have h1lt : k₁.val + 1 < n := by omega
    have h2lt : k₂.val + 1 < n := by omega
    have h0 : C i₁ ⟨k₁.val, h1lt0⟩ = C i₂ ⟨k₂.val, h2lt0⟩ := (Prod.ext_iff.mp h).1
    have h1 : C i₁ ⟨k₁.val + 1, h1lt⟩ = C i₂ ⟨k₂.val + 1, h2lt⟩ := (Prod.ext_iff.mp h).2
    have hi : i₁ = i₂ := hC.2 le_rfl h1lt h2lt h0 h1
    subst hi
    have hkfin : (⟨k₁.val, h1lt0⟩ : Fin n) = ⟨k₂.val, h2lt0⟩ := (hC.1 i₁).injective h0
    exact Prod.ext rfl (Fin.ext (congrArg (fun x : Fin n ↦ x.val) hkfin))
  have hcard : Fintype.card (Fin m × Fin (n - 1)) ≤ offDiag.card :=
    Finset.card_le_card_of_injOn adjPair (fun x _ ↦ hadj_mem x) (fun x _ y _ h ↦ hadj_inj h)
  have hoff_card : offDiag.card = n * n - n := by
    let diag : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).image fun x ↦ (x, x)
    have hdisj : Disjoint offDiag diag := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hab hdiag
      simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
      simp only [diag, Finset.mem_image, Finset.mem_univ, true_and] at hdiag
      rcases hdiag with ⟨c, hc⟩
      exact hab ((Prod.ext_iff.mp hc).1.symm.trans (Prod.ext_iff.mp hc).2)
    have hunion : offDiag ∪ diag = Finset.univ ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, diag, Finset.mem_image]
      constructor
      · intro _
        trivial
      · intro _
        rcases eq_or_ne a b with rfl | hne
        · exact Or.inr ⟨a, rfl⟩
        · exact Or.inl hne
    have hdiag_card : diag.card = n := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_univ, Fintype.card_fin]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, Finset.card_univ, Fintype.card_fin, hdiag_card] at hsum
    omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hoff_card] at hcard
  have hmul_eq : n * n - n = n * (n - 1) := by
    calc n * n - n
        = n * (n - 1 + 1) - n := by rw [Nat.sub_add_cancel hn]
      _ = n * (n - 1) + n - n := by ring_nf
      _ = n * (n - 1) := Nat.add_sub_cancel _ _
  rw [hmul_eq] at hcard
  exact Nat.le_of_mul_le_mul_right hcard (by omega)

/-- Cyclic reduction bound comparing circular and non-circular Florentine arrays: for every
`n : ℕ`, `circularFlorentineMaxRows (n + 1) ≤ florentineMaxRows n` (`F_c(n + 1) ≤ F(n)`). -/
theorem circularFlorentineMaxRows_succ_le_florentineMaxRows (n : ℕ) :
    circularFlorentineMaxRows (n + 1) ≤ florentineMaxRows n := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [circularFlorentineMaxRows_one]
    let C0 : Fin 1 → Fin 0 → Fin 0 := fun _ c ↦ Fin.elim0 c
    have hC0 : IsFlorentineArray C0 := by
      rw [isFlorentineArray_iff]
      exact ⟨fun _ ↦ ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩,
        fun _ _ c₁ ↦ Fin.elim0 c₁⟩
    exact le_florentineMaxRows (Fintype.card_fin 0) hC0 (fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂)
  have hn1 : 1 ≤ n := by omega
  set m : ℕ := circularFlorentineMaxRows (n + 1)
  have hex : ∃ C : Fin m → Fin (n + 1) → Fin (n + 1),
      IsCircularFlorentineArray C ∧ Function.Injective C :=
    exists_isCircularFlorentineArray_circularFlorentineMaxRows (n + 1)
  obtain ⟨C, hC, _⟩ := hex
  rw [isCircularFlorentineArray_def, isCircularTuscanArray_def] at hC
  let lastSym : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  choose posN hposN using fun i : Fin m ↦ (hC.1 i).surjective lastSym
  let shiftCol : Fin m → Fin n → Fin (n + 1) := fun i j ↦
    ⟨((posN i).val + 1 + j.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hshift_ne : ∀ (i : Fin m) (j : Fin n), shiftCol i j ≠ posN i := by
    intro i j heq
    have hval : ((posN i).val + 1 + j.val) % (n + 1) = (posN i).val :=
      congrArg (fun x : Fin (n + 1) ↦ x.val) heq
    have hp_lt : (posN i).val < n + 1 := (posN i).isLt
    have hj_lt : j.val < n := j.isLt
    rcases lt_or_ge ((posN i).val + 1 + j.val) (n + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have hlt2 : (posN i).val + 1 + j.val - (n + 1) < n + 1 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hval
      omega
  have hval_lt : ∀ (i : Fin m) (j : Fin n), (C i (shiftCol i j)).val < n := by
    intro i j
    have hne : C i (shiftCol i j) ≠ lastSym := by
      intro heq
      exact hshift_ne i j ((hC.1 i).injective (heq.trans (hposN i).symm))
    have hval_ne : (C i (shiftCol i j)).val ≠ n := fun hv ↦ hne (Fin.ext hv)
    have hle : (C i (shiftCol i j)).val < n + 1 := (C i (shiftCol i j)).isLt
    omega
  let C' : Fin m → Fin n → Fin n := fun i j ↦ ⟨(C i (shiftCol i j)).val, hval_lt i j⟩
  have hC' : IsFlorentineArray C' := by
    rw [isFlorentineArray_iff]
    refine ⟨fun i ↦ ?_, fun i₁ i₂ c₁ c₂ t ht h₁ h₂ ha hb ↦ ?_⟩
    · rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun j₁ j₂ hj ↦ ?_, by simp⟩
      have hval_eq : (C' i j₁).val = (C' i j₂).val := congrArg (fun x : Fin n ↦ x.val) hj
      have hcol_eq : shiftCol i j₁ = shiftCol i j₂ := (hC.1 i).injective (Fin.ext hval_eq)
      have hmod_eq : ((posN i).val + 1 + j₁.val) % (n + 1) =
          ((posN i).val + 1 + j₂.val) % (n + 1) := congrArg (fun x : Fin (n + 1) ↦ x.val) hcol_eq
      have hcast : ((((posN i).val + 1 + j₁.val : ℕ) : ZMod (n + 1))) =
          ((((posN i).val + 1 + j₂.val : ℕ) : ZMod (n + 1))) := by
        rw [← ZMod.natCast_mod ((posN i).val + 1 + j₁.val) (n + 1),
          ← ZMod.natCast_mod ((posN i).val + 1 + j₂.val) (n + 1), hmod_eq]
      push_cast at hcast
      have hj_cast : (j₁.val : ZMod (n + 1)) = (j₂.val : ZMod (n + 1)) :=
        add_left_cancel hcast
      have hj_val : j₁.val = j₂.val := by
        have h1 : ((j₁.val : ZMod (n + 1))).val = j₁.val :=
          ZMod.val_cast_of_lt (by omega)
        have h2 : ((j₂.val : ZMod (n + 1))).val = j₂.val :=
          ZMod.val_cast_of_lt (by omega)
        rw [← h1, ← h2, hj_cast]
      exact Fin.ext hj_val
    · have hval0 : (C' i₁ c₁).val = (C' i₂ c₂).val := congrArg (fun x : Fin n ↦ x.val) ha
      have hcol0 : C i₁ (shiftCol i₁ c₁) = C i₂ (shiftCol i₂ c₂) := Fin.ext hval0
      have hstep1 : shiftCol i₁ ⟨c₁.val + t, h₁⟩ =
          ⟨((shiftCol i₁ c₁).val + t) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
        ext
        simp only [shiftCol, Nat.mod_add_mod, Nat.add_assoc]
      have hstep2 : shiftCol i₂ ⟨c₂.val + t, h₂⟩ =
          ⟨((shiftCol i₂ c₂).val + t) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
        ext
        simp only [shiftCol, Nat.mod_add_mod, Nat.add_assoc]
      have hval1 : (C' i₁ ⟨c₁.val + t, h₁⟩).val = (C' i₂ ⟨c₂.val + t, h₂⟩).val :=
        congrArg (fun x : Fin n ↦ x.val) hb
      have hcol1 : C i₁ ⟨((shiftCol i₁ c₁).val + t) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
          C i₂ ⟨((shiftCol i₂ c₂).val + t) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
        rw [← hstep1, ← hstep2]
        exact Fin.ext hval1
      exact hC.2 ht (by omega) hcol0 hcol1
  have hC'inj : Function.Injective C' := by
    by_cases hn2 : 2 ≤ n
    · exact hC'.injective_rows hn2
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      have hm_le : m ≤ 1 := by
        simpa [m] using circularFlorentineMaxRows_le_sub_one (n := 2) le_rfl
      exact fun i₁ i₂ _ ↦ Fin.ext (by omega)
  exact le_florentineMaxRows (Fintype.card_fin n) hC' hC'inj

/-- Prime-factor lower bound on Florentine row counts: for `n ≥ 2` with smallest prime factor
`p = n.minFac`, `p - 1 ≤ florentineMaxRows n` (`p - 1 ≤ F(n)`). -/
theorem minFac_sub_one_le_florentineMaxRows {n : ℕ} (hn : 2 ≤ n) :
    n.minFac - 1 ≤ florentineMaxRows n :=
  le_trans (minFac_sub_one_le_circularFlorentineMaxRows hn)
    (circularFlorentineMaxRows_le_florentineMaxRows n)

/-- Predecessor prime-factor lower bound on Florentine row counts: for `n ≥ 2` with smallest prime
factor `p = n.minFac`, `p - 1 ≤ florentineMaxRows (n - 1)` (`p - 1 ≤ F(n - 1)`). -/
theorem minFac_sub_one_le_florentineMaxRows_pred {n : ℕ} (hn : 2 ≤ n) :
    n.minFac - 1 ≤ florentineMaxRows (n - 1) := by
  have hle := circularFlorentineMaxRows_succ_le_florentineMaxRows (n - 1)
  rw [Nat.sub_add_cancel (by omega)] at hle
  exact le_trans (minFac_sub_one_le_circularFlorentineMaxRows hn) hle

/-- Prime-order lower bound on Florentine row counts: when `p` is prime,
`p - 1 ≤ florentineMaxRows p` (`p - 1 ≤ F(p)`). -/
theorem sub_one_le_florentineMaxRows_of_prime {p : ℕ} (hp : Nat.Prime p) :
    p - 1 ≤ florentineMaxRows p := by
  simpa [hp.minFac_eq] using minFac_sub_one_le_florentineMaxRows hp.two_le

/-- Exact Florentine row count one below a prime: when `p` is prime,
`florentineMaxRows (p - 1) = p - 1` (`F(p - 1) = p - 1`). -/
theorem florentineMaxRows_pred_eq_of_prime {p : ℕ} (hp : Nat.Prime p) :
    florentineMaxRows (p - 1) = p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  refine le_antisymm (florentineMaxRows_le (by omega)) ?_
  simpa [hp.minFac_eq] using minFac_sub_one_le_florentineMaxRows_pred hp2

end NonCircularBounds

end PaperLib.FlorentineArray
