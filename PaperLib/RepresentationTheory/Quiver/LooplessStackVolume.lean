module

public import PaperLib.RepresentationTheory.Quiver.EulerDurfeeSeries
public import PaperLib.RepresentationTheory.Quiver.LooplessRepVolume

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nilpotent Moduli Stack Volume for One-Vertex Loopless Quivers

This module computes the exact nilpotent moduli stack volume for any one-vertex loopless quiver
`Q` (`[Unique Q]`, `[∀ a b : Q, IsEmpty (a ⟶ b)]`):
$$\mathrm{vol}(\underline{C}_d^{\mathrm{nil}}) = \frac{(-1)^{d(\ast)} q^{\binom{d(\ast)}{2}}}
{(q)_{d(\ast)}} = \frac{p^{d(\ast)}}{(p)_{d(\ast)}} \qquad (p = q^{-1}),$$
by matching the quiver partition-shift sum for `Quiver.nilpotentModuliStackVol` to the
column-stratified partition weights `Quiver.colVol` and applying the Euler--Durfee identity
`Quiver.sum_colVol_eq_pVal_div_pPoch`.

## Main declarations

* `Quiver.nilpotentModuliStackVol_of_unique_isEmpty`

## Source correspondence

* T. Bozec, O. Schiffmann, and E. Vasserot, *On the number of points of nilpotent quiver
  varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. **53** (2020), no. 6, 1501--1544.
* L. Gösmann and M. Reineke, *Motives of nullcones of quiver representations*, SIGMA **22**
  (2026), 020.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Quiver

open HahnSeries

/-! ### Nilpotent Moduli Stack Volume for One-Vertex Loopless Quivers -/

section ModuliStackVol

private lemma invQPochhammer_mul_qPochhammer (m : ℕ) :
    invQPochhammer m * TauCeti.qPochhammer qVal qVal m = 1 := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hpow : qVal * qVal ^ m = HahnSeries.single ((m : ℤ) + 1) (1 : ℚ) := by
      rw [← pow_succ', qVal_pow]; push_cast; rfl
    calc
      invQPochhammer (m + 1) * TauCeti.qPochhammer qVal qVal (m + 1)
          = (invQPochhammer (m + 1) * (1 - HahnSeries.single ((m : ℤ) + 1) 1)) *
              TauCeti.qPochhammer qVal qVal m := by
            rw [TauCeti.qPochhammer_succ, hpow]; ring
      _ = invQPochhammer m * TauCeti.qPochhammer qVal qVal m := by
            rw [invQPochhammer_mul_one_sub]
      _ = 1 := ih

private lemma qPochhammer_ne_zero' (m : ℕ) : TauCeti.qPochhammer qVal qVal m ≠ 0 := by
  intro h0
  have h1 := congrArg (invQPochhammer m * ·) h0
  rw [invQPochhammer_mul_qPochhammer, mul_zero] at h1
  exact one_ne_zero h1

private lemma invQPochhammer_eq_inv (m : ℕ) :
    invQPochhammer m = (TauCeti.qPochhammer qVal qVal m)⁻¹ := by
  apply mul_right_cancel₀ (qPochhammer_ne_zero' m)
  rw [invQPochhammer_mul_qPochhammer, inv_mul_cancel₀ (qPochhammer_ne_zero' m)]

private lemma qPochhammer_eq_pPoch (m : ℕ) :
    TauCeti.qPochhammer qVal qVal m =
      (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hq_succ :
        TauCeti.qPochhammer qVal qVal (m + 1) =
          TauCeti.qPochhammer qVal qVal m * (1 - qVal ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hfac : (1 - qVal ^ (m + 1)) =
        (-1 : LaurentSeries ℚ) * qVal ^ (m + 1) * (1 - pVal ^ (m + 1)) := by
      have hpq : qVal ^ (m + 1) * pVal ^ (m + 1) = 1 := by
        rw [← mul_pow, mul_comm qVal pVal, pVal_mul_qVal, one_pow]
      calc
        1 - qVal ^ (m + 1) = qVal ^ (m + 1) * pVal ^ (m + 1) - qVal ^ (m + 1) := by rw [hpq]
        _ = (-1 : LaurentSeries ℚ) * qVal ^ (m + 1) * (1 - pVal ^ (m + 1)) := by ring
    have hchoose : (m + 1).choose 2 + (m + 1) = m.choose 2 + m + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hq_succ, ih, hfac, pPoch_succ, pow_succ (-1 : LaurentSeries ℚ) m, qVal_pow, hchoose]
    have hsing :
        HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) (1 : ℚ) *
            HahnSeries.single ((m + 1 : ℕ) : ℤ) 1 =
          HahnSeries.single (((m.choose 2 + m + (m + 1) : ℕ) : ℤ)) 1 := by
      rw [HahnSeries.single_mul_single, one_mul]; push_cast; rfl
    calc
      ((-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m) *
          ((-1 : LaurentSeries ℚ) * HahnSeries.single ((m + 1 : ℕ) : ℤ) 1 *
            (1 - pVal ^ (m + 1)))
          = ((-1 : LaurentSeries ℚ) ^ m * (-1)) *
              (HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 *
                HahnSeries.single ((m + 1 : ℕ) : ℤ) 1) *
              (pPoch m * (1 - pVal ^ (m + 1))) := by ring
      _ = (-1 : LaurentSeries ℚ) ^ m * (-1) *
            HahnSeries.single ((m.choose 2 + m + (m + 1) : ℕ) : ℤ) 1 *
            (pPoch m * (1 - pVal ^ (m + 1))) := by rw [hsing]

private lemma two_mul_choose_two_add' (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ k ihk => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma repVol_term_eq_pVal (m : ℕ) :
    (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single (-(m.choose 2 : ℤ)) 1 * invQPochhammer m =
      pVal ^ (m ^ 2) / pPoch m := by
  let D : LaurentSeries ℚ :=
    (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m
  have hD : D ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (HahnSeries.single_ne_zero one_ne_zero)) (pPoch_ne_zero m)
  rw [invQPochhammer_eq_inv, qPochhammer_eq_pPoch, pVal_pow]
  change (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single (-(m.choose 2 : ℤ)) 1 * D⁻¹ = _
  rw [← div_eq_mul_inv, div_eq_div_iff hD (pPoch_ne_zero m)]
  have hexp :
      HahnSeries.single (-(m.choose 2 : ℤ)) (1 : ℚ) =
        HahnSeries.single (-((m ^ 2 : ℕ) : ℤ)) 1 *
          HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul,
      show -((m ^ 2 : ℕ) : ℤ) + ((m.choose 2 + m : ℕ) : ℤ) = -(m.choose 2 : ℤ) by
        have h2 := two_mul_choose_two_add' m
        zify at h2 ⊢
        linarith]
  rw [hexp]
  dsimp only [D]
  ring

private lemma moduliVol_target_eq_pVal (m : ℕ) :
    (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single (m.choose 2 : ℤ) 1 * invQPochhammer m =
      pVal ^ m / pPoch m := by
  let D : LaurentSeries ℚ :=
    (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m
  have hD : D ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (HahnSeries.single_ne_zero one_ne_zero)) (pPoch_ne_zero m)
  rw [invQPochhammer_eq_inv, qPochhammer_eq_pPoch, pVal_pow]
  change (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single (m.choose 2 : ℤ) 1 * D⁻¹ = _
  rw [← div_eq_mul_inv, div_eq_div_iff hD (pPoch_ne_zero m)]
  have hexp :
      HahnSeries.single (m.choose 2 : ℤ) (1 : ℚ) =
        HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul,
      show -(m : ℤ) + ((m.choose 2 + m : ℕ) : ℤ) = (m.choose 2 : ℤ) by push_cast; ring]
  rw [hexp]
  dsimp only [D]
  ring

private lemma eulerForm_unique_isEmpty {Q : Type*} [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (u v : Q → ℤ) :
    TauCeti.eulerForm Q u v = u default * v default := by
  rw [TauCeti.eulerForm_eq_sum_card]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_eq_zero, Nat.cast_zero,
    zero_mul, sub_zero]

private lemma list_map_div_prod {α R : Type*} [Field R] (f g : α → R) (l : List α) :
    (l.map fun a ↦ f a / g a).prod = (l.map f).prod / (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih]; simp [div_mul_div_comm]

private lemma list_map_pow_prod {α R : Type*} [Monoid R] (x : R) (e : α → ℕ) (l : List α) :
    (l.map fun a ↦ x ^ e a).prod = x ^ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]

private lemma partitionShift_ofNat {Q : Type*} [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)]
    (ls : List (ℕ × ℕ)) (h1 : ∀ a ∈ ls, 1 ≤ a.1) :
    partitionShift Q (ls.map fun a ↦ (a.1, fun _ : Q ↦ a.2)) =
      -((((ls.map fun a ↦ (a.1 - 1) * a.2 ^ 2).sum +
        ∑ u : Fin ls.length, ∑ v : Fin ls.length,
          if u < v then 2 * ls[u].1 * ls[u].2 * ls[v].2 else 0 : ℕ) : ℕ) : ℤ) := by
  let ofNat : List (ℕ × ℕ) → List (ℕ × (Q → ℕ)) := List.map fun a ↦ (a.1, fun _ ↦ a.2)
  rw [partitionShift_def]
  have h1sum :
      ((ofNat ls).map fun p ↦ ((p.1 : ℤ) - 1) *
          TauCeti.eulerForm Q (Nat.cast ∘ p.2) (Nat.cast ∘ p.2)).sum =
        ((ls.map fun a ↦ (a.1 - 1) * a.2 ^ 2).sum : ℕ) := by
    induction ls with
    | nil => simp [ofNat]
    | cons a ls ih =>
      have ha1 := h1 a (by simp)
      have ih' := ih fun b hb ↦ h1 b (by simp [hb])
      simp only [ofNat, List.map_cons, List.sum_cons, Nat.cast_add] at ih' ⊢
      rw [eulerForm_unique_isEmpty]
      change ((a.1 : ℤ) - 1) * ((a.2 : ℤ) * (a.2 : ℤ)) + _ = _
      rw [ih', Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_one, Nat.cast_pow, sq]
  have h2sum :
      (∑ u : Fin (ofNat ls).length, ∑ v : Fin (ofNat ls).length,
        if u < v then
          ((ofNat ls)[u].1 : ℤ) *
            TauCeti.titsPolarForm Q (Nat.cast ∘ (ofNat ls)[u].2) (Nat.cast ∘ (ofNat ls)[v].2)
        else 0) =
      ((∑ u : Fin ls.length, ∑ v : Fin ls.length,
        if u < v then 2 * ls[u].1 * ls[u].2 * ls[v].2 else 0 : ℕ) : ℤ) := by
    let τ : Fin ls.length ≃ Fin (ofNat ls).length := finCongr (List.length_map _).symm
    rw [← Equiv.sum_comp τ]
    simp_rw [← Equiv.sum_comp τ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hlt : τ u < τ v ↔ u < v := by simp [τ]
    simp only [hlt]
    split_ifs with huv
    · rw [TauCeti.titsPolarForm_def, eulerForm_unique_isEmpty, eulerForm_unique_isEmpty]
      have h1u : (ofNat ls)[τ u].1 = ls[u].1 := by simp [ofNat, τ]
      have h2u : (ofNat ls)[τ u].2 default = ls[u].2 := by simp [ofNat, τ]
      have h2v : (ofNat ls)[τ v].2 default = ls[v].2 := by simp [ofNat, τ]
      change ((ofNat ls)[τ u].1 : ℤ) *
          (((ofNat ls)[τ u].2 default : ℤ) * ((ofNat ls)[τ v].2 default : ℤ) +
            ((ofNat ls)[τ v].2 default : ℤ) * ((ofNat ls)[τ u].2 default : ℤ)) = _
      rw [h1u, h2u, h2v]
      push_cast; ring
    · simp
  rw [h1sum, h2sum, Nat.cast_add]; ring

private lemma moduliStackVol_eq_sum_colVol (Q : Type*) [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (n : ℕ) :
    nilpotentModuliStackVol Q (fun _ : Q ↦ n) =
      ∑ k ∈ Finset.Iic n, colVol n k := by
  classical
  let d : Q → ℕ := fun _ ↦ n
  rw [nilpotentModuliStackVol_eq_sum]
  let toNat : List (ℕ × (Q → ℕ)) → List (ℕ × ℕ) := List.map fun p ↦ (p.1, p.2 default)
  let ofNat : List (ℕ × ℕ) → List (ℕ × (Q → ℕ)) := List.map fun a ↦ (a.1, fun _ ↦ a.2)
  have hleft : ∀ ps : List (ℕ × (Q → ℕ)), ofNat (toNat ps) = ps := fun ps ↦ by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [toNat, ofNat, List.map_cons, List.cons.injEq]
      exact ⟨Prod.ext rfl (funext fun i ↦ by rw [Unique.eq_default i]), ih⟩
  have hright : ∀ ls : List (ℕ × ℕ), toNat (ofNat ls) = ls := fun ls ↦ by
    induction ls with
    | nil => rfl
    | cons a ls ih => simp only [toNat, ofNat, List.map_cons, ih]
  have hnat :
      (∑ ps ∈ dimPartitions Q d,
        HahnSeries.single (partitionShift Q ps) 1 *
          (ps.map fun p ↦ nilpotentRepStackVol Q p.2).prod) =
      ∑ ls ∈ natPartitions n, pVal ^ (colExp ls) / (ls.map fun a ↦ pPoch a.2).prod := by
    refine Finset.sum_nbij' toNat ofNat ?_ ?_ ?_ ?_ ?_
    · intro ps hps
      rw [mem_dimPartitions] at hps
      rw [mem_natPartitions]
      refine ⟨fun a ha ↦ ?_, ?_, ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hp1, hp2⟩ := hps.1 p hp
        refine ⟨hp1, Nat.pos_of_ne_zero fun h0 ↦ hp2 ?_⟩
        dsimp only at h0
        ext i; rw [Unique.eq_default i, h0]; rfl
      · simpa only [toNat] using
          (List.pairwise_map (R := fun a b : ℕ × ℕ ↦ a.1 < b.1)).mpr hps.2.1
      · have heval := congrFun hps.2.2 default
        clear hleft hright
        have hs : ∀ l : List (ℕ × (Q → ℕ)),
            ((l.map fun p : ℕ × (Q → ℕ) ↦ p.1 • p.2).sum) default =
              ((toNat l).map fun a ↦ a.1 * a.2).sum := fun l ↦ by
          induction l with
          | nil => simp [toNat]
          | cons p l ihl =>
            simp only [toNat, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, ihl]
        simpa [d] using (hs ps).symm.trans heval
    · intro ls hls
      rw [mem_natPartitions] at hls
      rw [mem_dimPartitions]
      refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        obtain ⟨ha1, ha2⟩ := hls.1 a ha
        exact ⟨ha1, fun h0 ↦ ha2.ne' (congrFun h0 default)⟩
      · simpa only [ofNat] using
          (List.pairwise_map (R := fun p q : ℕ × (Q → ℕ) ↦ p.1 < q.1)).mpr hls.2.1
      · ext i
        rw [Unique.eq_default i]
        change ((ofNat ls).map fun p : ℕ × (Q → ℕ) ↦ p.1 • p.2).sum default = n
        clear hleft hright
        have hs : ∀ l : List (ℕ × ℕ),
            ((ofNat l).map fun p : ℕ × (Q → ℕ) ↦ p.1 • p.2).sum default =
              (l.map fun a ↦ a.1 * a.2).sum :=
          fun l ↦ by
            induction l with
            | nil => simp [ofNat]
            | cons a l ihl =>
              simp only [ofNat, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, ihl]
        exact (hs ls).trans hls.2.2
    · intro ps _; exact hleft ps
    · intro ls _; exact hright ls
    · intro ps hps
      rw [mem_dimPartitions] at hps
      have h1 : ∀ a ∈ toNat ps, 1 ≤ a.1 := fun a ha ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact (hps.1 p hp).1
      rw [← hleft ps, hright]
      set ls := toNat ps
      rw [partitionShift_ofNat ls h1, ← pVal_pow]
      have hprod :
          ((ofNat ls).map fun p ↦ nilpotentRepStackVol Q p.2).prod =
            pVal ^ (ls.map fun a ↦ a.2 ^ 2).sum / (ls.map fun a ↦ pPoch a.2).prod := by
        simp only [ofNat, List.map_map, Function.comp_def, nilpotentRepStackVol_of_unique_isEmpty,
          repVol_term_eq_pVal]
        rw [list_map_div_prod, list_map_pow_prod]
      rw [hprod, ← mul_div_assoc, ← pow_add]
      congr 2
      rw [colExp_def]
      have hsum1 : ∀ l : List (ℕ × ℕ), (∀ a ∈ l, 1 ≤ a.1) →
          (l.map fun a ↦ (a.1 - 1) * a.2 ^ 2).sum + (l.map fun a ↦ a.2 ^ 2).sum =
            (l.map fun a ↦ a.1 * a.2 ^ 2).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hl
          have ha1 := hl a (by simp)
          have ih' := ih fun b hb ↦ hl b (by simp [hb])
          simp only [List.map_cons, List.sum_cons]
          have ha : (a.1 - 1) * a.2 ^ 2 + a.2 ^ 2 = a.1 * a.2 ^ 2 := by
            calc
              (a.1 - 1) * a.2 ^ 2 + a.2 ^ 2 = ((a.1 - 1) + 1) * a.2 ^ 2 := by ring
              _ = a.1 * a.2 ^ 2 := by rw [Nat.sub_add_cancel ha1]
          omega
      have := hsum1 ls h1
      omega
  rw [hnat]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := natPartitions n) (t := Finset.Iic n)
    (g := fun ls ↦ (ls.map Prod.snd).sum)
    (fun ls hls ↦ by
      rw [Finset.mem_Iic]
      rw [mem_natPartitions] at hls
      have hle : ∀ l : List (ℕ × ℕ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2) →
          (l.map Prod.snd).sum ≤ (l.map fun a ↦ a.1 * a.2).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hl
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          have ha1 := (hl a (by simp)).1
          have ha_le : a.2 ≤ a.1 * a.2 := Nat.le_mul_of_pos_left a.2 ha1
          exact Nat.add_le_add ha_le (ih fun b hb ↦ hl b (by simp [hb]))
      have := hle ls hls.1
      omega)
    (fun ls ↦ pVal ^ (colExp ls) / (ls.map fun a ↦ pPoch a.2).prod)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [colVol_def, colPartitions_def]

/-- **Moduli stack volume of a one-vertex loopless quiver** (Euler--Durfee identity): for any
`[Unique Q]` quiver with no arrows,
$$\mathrm{vol}(\underline{C}_d^{\mathrm{nil}}) = \frac{(-1)^{d(\ast)} q^{\binom{d(\ast)}{2}}}
{(q)_{d(\ast)}}.$$ -/
theorem nilpotentModuliStackVol_of_unique_isEmpty (Q : Type*) [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (d : Q → ℕ) :
    nilpotentModuliStackVol Q d =
      (-1 : LaurentSeries ℚ) ^ (d default) *
        HahnSeries.single ((d default).choose 2 : ℤ) 1 *
        invQPochhammer (d default) := by
  have heq : d = fun _ : Q ↦ d default := funext fun i ↦ by rw [Unique.eq_default i]
  rw [heq, moduliStackVol_eq_sum_colVol Q (d default), sum_colVol_eq_pVal_div_pPoch,
    moduliVol_target_eq_pVal]

end ModuliStackVol

end Quiver
