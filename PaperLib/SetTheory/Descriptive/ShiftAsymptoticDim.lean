module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.SetTheory.Descriptive.ShiftMarker

import PaperLib.SetTheory.Descriptive.FiniteIndexHyperfinite
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import Mathlib.Topology.MetricSpace.Polish

/-!
# Shift Graph Asymptotic Dimension and Hyperfiniteness of Shift Tail Equivalence

This module proves Conley–Jackson–Marks–Seward–Tucker-Drob's theorem that $(S^\mathbb{N}, \rho_s)$
has Borel asymptotic dimension at most $1$ (`[ConJacMarSewTuc20, Lemma 8.3]`) and
Dougherty–Jackson–Kechris's theorem that shift tail equivalence $R = E_{\rho_s}$ on $S^\mathbb{N}$
is hyperfinite (`[DJK, Corollary 8.2]`), proved under standard Lean axioms:

1. **Borel asymptotic dimension $\le 1$
   (`PiNat.hasBorelAsymptoticDimLe_one_shiftFunctionalGraph`)**:
   combining `PiNat.exists_shift_forward_marker` on the aperiodic locus with cycle/height annular
   cuts on each eventually periodic component establishes
   `HasBorelAsymptoticDimLe (shiftFunctionalGraph S).pathEDist 1` for every finite standard Borel
   alphabet `S`.
2. **Hyperfiniteness of shift tail equivalence (`PiNat.isHyperfiniteBorel_shiftTailEquivSetoid`)**:
   proved on `ℕ → Bool` via nested forward markers minus their intersection using
   `Setoid.IsHyperfiniteBorel.of_exists_isSmooth`, and lifted to any countable standard Borel
   alphabet `S` via unary block coding.
3. **Witnesses**: non-vacuity and sharpness (`Fin 2` attains exact asymptotic dimension `1`,
   and `Unit` collapses to asymptotic dimension `0`).

## Main declarations

- `PiNat.hasBorelAsymptoticDimLe_one_shiftFunctionalGraph`:
  $\mathrm{asdim}_B(S^\mathbb{N}, \rho_s) \le 1$ for finite alphabets `S`.
- `PiNat.isHyperfiniteBorel_shiftTailEquivSetoid`: hyperfiniteness of
  `PiNat.shiftTailEquivSetoid S` for any countable standard Borel alphabet `S`.
- `PiNat.hasBorelAsymptoticDimLe_one_shift_fin_two`,
  `PiNat.not_hasBorelAsymptoticDimLe_zero_shift_fin_two`,
  `PiNat.hasBorelAsymptoticDimLe_zero_shift_unit`: non-vacuity and sharpness witnesses.

## References

* Petr Naryshkin, Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary
  actions of hyperbolic groups*, arXiv:2306.02056 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Descriptive Function MeasureTheory Set
open scoped ENNReal

namespace PiNat

section AsymptoticDimensionOne

variable {S : Type*}

private noncomputable def preperiod (x : ℕ → S) : ℕ :=
  @dite _ (∃ a b : ℕ, a < b ∧ shift^[a] x = shift^[b] x) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun a ↦ ∃ b : ℕ, a < b ∧ shift^[a] x = shift^[b] x)
      (Classical.decPred _) h)
    (fun _ ↦ 0)

private lemma preperiod_spec {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S) :
    ∃ b : ℕ, preperiod x < b ∧ shift^[preperiod x] x = shift^[b] x := by
  classical
  have hx' : ∃ a b : ℕ, a < b ∧ shift^[a] x = shift^[b] x := hx
  dsimp [preperiod]
  rw [dite_eq_left hx']
  exact @Nat.find_spec (fun a ↦ ∃ b : ℕ, a < b ∧ shift^[a] x = shift^[b] x)
    (Classical.decPred _) hx'

private lemma preperiod_min {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S) {a b : ℕ}
    (hab : a < b) (heq : shift^[a] x = shift^[b] x) : preperiod x ≤ a := by
  classical
  have hx' : ∃ a b : ℕ, a < b ∧ shift^[a] x = shift^[b] x := hx
  dsimp [preperiod]
  rw [dite_eq_left hx']
  exact @Nat.find_min' (fun a ↦ ∃ b : ℕ, a < b ∧ shift^[a] x = shift^[b] x)
    (Classical.decPred _) hx' a ⟨b, hab, heq⟩

private lemma shift_iterate_preperiod_mem_periodic {x : ℕ → S}
    (hx : x ∈ shiftEventuallyPeriodicSet S) :
    shift^[preperiod x] x ∈ shiftPeriodicSet S := by
  obtain ⟨b, hab, heq⟩ := preperiod_spec hx
  refine ⟨b - preperiod x, by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, ← heq]

private lemma preperiod_shift_eq {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S) :
    preperiod (shift x) = preperiod x - 1 := by
  have hsx : shift x ∈ shiftEventuallyPeriodicSet S :=
    mem_shiftEventuallyPeriodicSet_shift_iff.mpr hx
  obtain ⟨b, hab, heq⟩ := preperiod_spec hx
  rcases ha : preperiod x with _ | a'
  · rw [ha] at hab heq
    have h0 : shift^[0] (shift x) = shift^[b] (shift x) := by
      have h1 := Function.iterate_succ_apply' shift b x
      have h2 := Function.iterate_succ_apply shift b x
      rw [Function.iterate_zero_apply] at heq ⊢
      rw [← h2, h1, ← heq]
    exact Nat.eq_zero_of_le_zero (preperiod_min hsx hab h0)
  · rw [ha] at hab heq
    have heq' : shift^[a'] (shift x) = shift^[b - 1] (shift x) := by
      have h1 := Function.iterate_succ_apply shift a' x
      have h2 := Function.iterate_succ_apply shift (b - 1) x
      have hsub : (b - 1).succ = b := by omega
      rw [hsub] at h2
      rw [← h1, heq, h2]
    have hle : preperiod (shift x) ≤ a' := preperiod_min hsx (by omega) heq'
    have hge : a' ≤ preperiod (shift x) := by
      obtain ⟨b', hb', heq_s⟩ := preperiod_spec hsx
      have hsucc : preperiod (shift x) + 1 < b' + 1 := by omega
      have hmin := preperiod_min hx hsucc (by
        simpa only [Function.iterate_succ_apply] using heq_s)
      omega
    exact (le_antisymm hle hge).trans (by simp)

private lemma preperiod_shift_iterate_eq {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S)
    (t : ℕ) : preperiod (shift^[t] x) = preperiod x - t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (mem_shiftEventuallyPeriodicSet_shift_iff.mpr hx),
      preperiod_shift_eq hx]
    omega

private lemma shift_iterate_mod_eq {x : ℕ → S} {p : ℕ} (hper : shift^[p] x = x) (n : ℕ) :
    shift^[n] x = shift^[n % p] x := by
  have hq : ∀ q : ℕ, shift^[q * p + n % p] x = shift^[n % p] x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.add_mul, Nat.one_mul, add_assoc, add_comm p (n % p), ← add_assoc,
        Function.iterate_add_apply, hper, ih]
  have hdiv := Nat.div_add_mod n p
  rw [← hq (n / p), mul_comm, hdiv]

private noncomputable def canonCycleBase (S : Type*) (q : Quotient (shiftTailEquivSetoid S)) :
    ℕ → S :=
  @dite _ (∃ z : ℕ → S, z ∈ shiftPeriodicSet S ∧ Quotient.mk (shiftTailEquivSetoid S) z = q)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ _ ↦ Quotient.out q 0)

private lemma canonCycleBase_spec {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S) :
    canonCycleBase S ⟦x⟧ ∈ shiftPeriodicSet S ∧
      Quotient.mk (shiftTailEquivSetoid S) (canonCycleBase S ⟦x⟧) = ⟦x⟧ := by
  classical
  have hex : ∃ z : ℕ → S, z ∈ shiftPeriodicSet S ∧ Quotient.mk (shiftTailEquivSetoid S) z = ⟦x⟧ :=
    ⟨shift^[preperiod x] x, shift_iterate_preperiod_mem_periodic hx,
      Quotient.sound ⟨0, preperiod x, rfl⟩⟩
  dsimp [canonCycleBase]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

private noncomputable def canonPeriod (S : Type*) (q : Quotient (shiftTailEquivSetoid S)) : ℕ :=
  @dite _ (canonCycleBase S q ∈ shiftPeriodicSet S) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 1)

private lemma canonPeriod_spec {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S) :
    1 ≤ canonPeriod S ⟦x⟧ ∧
      shift^[canonPeriod S ⟦x⟧] (canonCycleBase S ⟦x⟧) = canonCycleBase S ⟦x⟧ := by
  classical
  have hc := (canonCycleBase_spec hx).1
  dsimp [canonPeriod]
  rw [dite_eq_left hc]
  exact @Nat.find_spec _ (Classical.decPred _) hc

private lemma canonPeriod_min {x : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S) {p : ℕ}
    (hp1 : 1 ≤ p) (hper : shift^[p] (canonCycleBase S ⟦x⟧) = canonCycleBase S ⟦x⟧) :
    canonPeriod S ⟦x⟧ ≤ p := by
  classical
  have hc := (canonCycleBase_spec hx).1
  dsimp [canonPeriod]
  rw [dite_eq_left hc]
  exact @Nat.find_min' _ (Classical.decPred _) hc p ⟨hp1, hper⟩

private noncomputable def cycleIdx {x : ℕ → S} (z : ℕ → S) : ℕ :=
  @dite _ (∃ i : ℕ, z = shift^[i] (canonCycleBase S ⟦x⟧)) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

private lemma exists_shift_iterate_canonCycleBase {x z : ℕ → S}
    (hx : x ∈ shiftEventuallyPeriodicSet S) (hz : z ∈ shiftPeriodicSet S)
    (hzq : (⟦z⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦x⟧) :
    ∃ i : ℕ, z = shift^[i] (canonCycleBase S ⟦x⟧) := by
  have hrel : ShiftTailEquiv z (canonCycleBase S ⟦x⟧) :=
    Quotient.exact (hzq.trans (canonCycleBase_spec hx).2.symm)
  obtain ⟨a, b, hab⟩ := hrel
  obtain ⟨pz, hpz1, hpz⟩ := hz
  have hz_iter : ∀ q : ℕ, shift^[q * pz] z = z := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.add_mul, Nat.one_mul, Function.iterate_add_apply, hpz, ih]
  have hle : a ≤ a * pz := Nat.le_mul_of_pos_right a hpz1
  refine ⟨a * pz - a + b, ?_⟩
  calc z = shift^[a * pz] z := (hz_iter a).symm
    _ = shift^[a * pz - a + a] z := by rw [Nat.sub_add_cancel hle]
    _ = shift^[a * pz - a] (shift^[a] z) := Function.iterate_add_apply _ _ _ _
    _ = shift^[a * pz - a] (shift^[b] (canonCycleBase S ⟦x⟧)) := by rw [hab]
    _ = shift^[a * pz - a + b] (canonCycleBase S ⟦x⟧) :=
        (Function.iterate_add_apply _ _ _ _).symm

private lemma cycleIdx_spec {x z : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S)
    (hz : z ∈ shiftPeriodicSet S)
    (hzq : (⟦z⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦x⟧) :
    cycleIdx (x := x) z < canonPeriod S ⟦x⟧ ∧
      z = shift^[cycleIdx (x := x) z] (canonCycleBase S ⟦x⟧) := by
  classical
  have hex := exists_shift_iterate_canonCycleBase hx hz hzq
  obtain ⟨hp1, hper⟩ := canonPeriod_spec hx
  obtain ⟨i₀, hi₀⟩ := exists_shift_iterate_canonCycleBase hx hz hzq
  have hmod : z = shift^[i₀ % canonPeriod S ⟦x⟧] (canonCycleBase S ⟦x⟧) := by
    rw [hi₀]; exact shift_iterate_mod_eq hper i₀
  have hlt : i₀ % canonPeriod S ⟦x⟧ < canonPeriod S ⟦x⟧ := Nat.mod_lt _ hp1
  dsimp [cycleIdx]
  rw [dite_eq_left hex]
  exact ⟨lt_of_le_of_lt (@Nat.find_min' _ (Classical.decPred _) hex _ hmod) hlt,
    @Nat.find_spec _ (Classical.decPred _) hex⟩

private lemma cycleIdx_eq_of_eq {x z : ℕ → S} (hx : x ∈ shiftEventuallyPeriodicSet S)
    {i : ℕ} (hi : i < canonPeriod S ⟦x⟧) (heq : z = shift^[i] (canonCycleBase S ⟦x⟧)) :
    cycleIdx (x := x) z = i := by
  classical
  have hz : z ∈ shiftPeriodicSet S := by
    obtain ⟨hp1, hper⟩ := canonPeriod_spec hx
    refine ⟨canonPeriod S ⟦x⟧, hp1, ?_⟩
    rw [heq, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hzq : (⟦z⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦x⟧ := by
    rw [heq]
    exact (Quotient.sound (show ShiftTailEquiv _ _ from ⟨0, i, rfl⟩)).trans
      (canonCycleBase_spec hx).2
  obtain ⟨hj_lt, hj_eq⟩ := cycleIdx_spec hx hz hzq
  set j := cycleIdx (x := x) z
  obtain ⟨hp1, hper⟩ := canonPeriod_spec hx
  have heq_ij : shift^[j] (canonCycleBase S ⟦x⟧) = shift^[i] (canonCycleBase S ⟦x⟧) :=
    hj_eq.symm.trans heq
  rcases lt_trichotomy j i with hji | hji | hij
  · have hper' : shift^[canonPeriod S ⟦x⟧ - i + j] (canonCycleBase S ⟦x⟧) =
        canonCycleBase S ⟦x⟧ := by
      calc shift^[canonPeriod S ⟦x⟧ - i + j] (canonCycleBase S ⟦x⟧)
          = shift^[canonPeriod S ⟦x⟧ - i] (shift^[j] (canonCycleBase S ⟦x⟧)) :=
            Function.iterate_add_apply _ _ _ _
        _ = shift^[canonPeriod S ⟦x⟧ - i] (shift^[i] (canonCycleBase S ⟦x⟧)) := by rw [heq_ij]
        _ = shift^[canonPeriod S ⟦x⟧] (canonCycleBase S ⟦x⟧) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
        _ = canonCycleBase S ⟦x⟧ := hper
    have hmin := canonPeriod_min hx (by omega) hper'
    omega
  · exact hji
  · have hper' : shift^[canonPeriod S ⟦x⟧ - j + i] (canonCycleBase S ⟦x⟧) =
        canonCycleBase S ⟦x⟧ := by
      calc shift^[canonPeriod S ⟦x⟧ - j + i] (canonCycleBase S ⟦x⟧)
          = shift^[canonPeriod S ⟦x⟧ - j] (shift^[i] (canonCycleBase S ⟦x⟧)) :=
            Function.iterate_add_apply _ _ _ _
        _ = shift^[canonPeriod S ⟦x⟧ - j] (shift^[j] (canonCycleBase S ⟦x⟧)) := by rw [heq_ij]
        _ = shift^[canonPeriod S ⟦x⟧] (canonCycleBase S ⟦x⟧) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj_lt.le]
        _ = canonCycleBase S ⟦x⟧ := hper
    have hmin := canonPeriod_min hx (by omega) hper'
    omega

private def cycleBlockIdx (W p i : ℕ) : ℕ :=
  if p < 2 * W then 0 else min (i / W) (p / W - 1)

private lemma cycleBlockIdx_diff_le {W p i j : ℕ} (hW : 1 ≤ W) (hi : i < p) (hj : j < p)
    (heq : cycleBlockIdx W p i = cycleBlockIdx W p j) :
    (i ≤ j → j - i ≤ 2 * W) ∧ (j ≤ i → i - j ≤ 2 * W) := by
  dsimp [cycleBlockIdx] at heq
  split_ifs at heq with hp
  · constructor <;> intro _ <;> omega
  · have hp2W : 2 * W ≤ p := by omega
    have hq2 : 2 ≤ p / W := Nat.le_div_iff_mul_le hW |>.mpr hp2W
    have hrem : p % W < W := Nat.mod_lt p hW
    have hdiv : p = p / W * W + p % W := by rw [mul_comm, Nat.div_add_mod]
    have hpW : (p / W - 1) * W + W = p / W * W := by
      calc (p / W - 1) * W + W = (p / W - 1 + 1) * W := by ring
        _ = p / W * W := by rw [Nat.sub_add_cancel (by omega)]
    have hbound : ∀ k < p, min (k / W) (p / W - 1) = p / W - 1 →
        (p / W - 1) * W ≤ k ∧ k < p / W * W + W := fun k hk hmin ↦ by
      have hge : p / W - 1 ≤ k / W := by
        by_contra hlt
        rw [min_eq_left (by omega : k / W ≤ p / W - 1)] at hmin
        omega
      refine ⟨(Nat.le_div_iff_mul_le hW).mp hge, ?_⟩
      omega
    by_cases hlast : min (i / W) (p / W - 1) = p / W - 1
    · have hiB := hbound i hi hlast
      have hjB := hbound j hj (heq.symm.trans hlast)
      constructor <;> intro _ <;> omega
    · have hi_lt : i / W < p / W - 1 := by
        by_contra hge
        exact hlast (min_eq_right (not_lt.mp hge))
      have hj_eq : j / W = i / W := by
        rw [min_eq_left hi_lt.le] at heq
        by_cases hj_last : j / W < p / W - 1
        · rw [min_eq_left hj_last.le] at heq; exact heq.symm
        · rw [min_eq_right (not_lt.mp hj_last)] at heq; omega
      have hi1 : (i / W) * W + i % W = i := by rw [mul_comm]; exact Nat.div_add_mod i W
      have hj1 : (j / W) * W + j % W = j := by rw [mul_comm]; exact Nat.div_add_mod j W
      have him := Nat.mod_lt i hW
      have hjm := Nat.mod_lt j hW
      rw [hj_eq] at hj1
      constructor <;> intro _ <;> omega

private lemma cycleBlockIdx_arc_at_most_two {W p i₀ : ℕ} (hW : 1 ≤ W) (hi₀ : i₀ < p)
    (_hp : 1 ≤ p) :
    ∃ b₁ b₂ : ℕ, ∀ s : ℕ, s < W →
      cycleBlockIdx W p ((i₀ + s) % p) = b₁ ∨ cycleBlockIdx W p ((i₀ + s) % p) = b₂ := by
  dsimp [cycleBlockIdx]
  by_cases hp2W : p < 2 * W
  · exact ⟨0, 0, fun s _ ↦ Or.inl (by simp [hp2W])⟩
  · simp only [ite_eq_right hp2W]
    have hq2 : 2 ≤ p / W := Nat.le_div_iff_mul_le hW |>.mpr (by omega)
    have hdiv : p = p / W * W + p % W := by rw [mul_comm, Nat.div_add_mod]
    have hq_le_p : (p / W - 1) * W + W ≤ p := by
      have : p / W * W ≤ p := by omega
      calc (p / W - 1) * W + W = (p / W - 1 + 1) * W := by ring
        _ = p / W * W := by rw [Nat.sub_add_cancel (by omega)]
        _ ≤ p := this
    by_cases hlast : i₀ / W < p / W - 1
    · refine ⟨i₀ / W, min (i₀ / W + 1) (p / W - 1), fun s hs ↦ ?_⟩
      have hi₀_lt : i₀ < (p / W - 1) * W := by
        have := Nat.div_add_mod i₀ W
        have := Nat.mod_lt i₀ hW
        have : i₀ / W + 1 ≤ p / W - 1 := hlast
        nlinarith
      have his_lt : i₀ + s < p := by omega
      rw [Nat.mod_eq_of_lt his_lt]
      have hdiv_le : i₀ / W ≤ (i₀ + s) / W := Nat.div_le_div_right (Nat.le_add_right i₀ s)
      have hdiv_hi : (i₀ + s) / W ≤ i₀ / W + 1 := by
        refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hW).mpr ?_)
        have := Nat.div_add_mod i₀ W
        have := Nat.mod_lt i₀ hW
        nlinarith
      rcases eq_or_lt_of_le hdiv_le with heq | hgt
      · left; rw [← heq]; exact min_eq_left hlast.le
      · right; have heq1 : (i₀ + s) / W = i₀ / W + 1 := by omega
        rw [heq1]
    · refine ⟨p / W - 1, 0, fun s hs ↦ ?_⟩
      have hi₀_ge : p / W - 1 ≤ i₀ / W := not_lt.mp hlast
      by_cases his_lt : i₀ + s < p
      · left
        rw [Nat.mod_eq_of_lt his_lt]
        exact min_eq_right (hi₀_ge.trans (Nat.div_le_div_right (Nat.le_add_right i₀ s)))
      · right
        have his_ge : p ≤ i₀ + s := not_lt.mp his_lt
        have hlt2p : i₀ + s < p + W := by omega
        have hmod : (i₀ + s) % p = i₀ + s - p := by
          rw [Nat.mod_eq_sub_mod his_ge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hdiv0 : (i₀ + s - p) / W = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv0]; simp

private lemma cycleIdx_congr_quot {x₁ x₂ z : ℕ → S}
    (hq : (⟦x₁⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦x₂⟧) :
    cycleIdx (x := x₁) z = cycleIdx (x := x₂) z := by
  dsimp [cycleIdx]
  rw [hq]

private noncomputable def tagP (W : ℕ) (z : ℕ → S) : ℕ × (ℕ → S) × ℕ :=
  if preperiod z < W then
    (0, canonCycleBase S ⟦z⟧,
      cycleBlockIdx W (canonPeriod S ⟦z⟧) (cycleIdx (x := z) (shift^[preperiod z] z)))
  else
    (1 + preperiod z / W, shift^[preperiod z % W] z, 0)

private lemma tagP_arc_at_most_two {W : ℕ} (hW : 1 ≤ W) {x : ℕ → S}
    (hx : x ∈ shiftEventuallyPeriodicSet S) :
    ∃ v₁ v₂ : ℕ × (ℕ → S) × ℕ, ∀ t : ℕ, t < W →
      tagP W (shift^[t] x) = v₁ ∨ tagP W (shift^[t] x) = v₂ := by
  by_cases hdx : preperiod x < W
  · set i₀ := cycleIdx (x := x) (shift^[preperiod x] x)
    obtain ⟨hp1, hper⟩ := canonPeriod_spec hx
    obtain ⟨hi₀_lt, hi₀_eq⟩ := cycleIdx_spec hx (shift_iterate_preperiod_mem_periodic hx)
      (Quotient.sound ⟨0, preperiod x, rfl⟩)
    obtain ⟨b₁, b₂, hb⟩ := cycleBlockIdx_arc_at_most_two hW hi₀_lt hp1
    refine ⟨(0, canonCycleBase S ⟦x⟧, b₁), (0, canonCycleBase S ⟦x⟧, b₂), fun t ht ↦ ?_⟩
    have hqt : (⟦shift^[t] x⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦x⟧ :=
      Quotient.sound ⟨0, t, rfl⟩
    have hd_lt : preperiod (shift^[t] x) < W := by
      rw [preperiod_shift_iterate_eq hx t]; omega
    dsimp [tagP]
    rw [ite_eq_left hd_lt, hqt]
    by_cases htd : t ≤ preperiod x
    · have hsh_eq : shift^[preperiod (shift^[t] x)] (shift^[t] x) = shift^[preperiod x] x := by
        rw [preperiod_shift_iterate_eq hx t, ← Function.iterate_add_apply, Nat.sub_add_cancel htd]
      have hidx_eq :
          cycleIdx (x := shift^[t] x) (shift^[preperiod (shift^[t] x)] (shift^[t] x)) = i₀ := by
        rw [hsh_eq, cycleIdx_congr_quot hqt]
      rw [hidx_eq]
      have h0 := hb 0 hW
      rw [add_zero, Nat.mod_eq_of_lt hi₀_lt] at h0
      rcases h0 with h1 | h2
      · left; rw [h1]
      · right; rw [h2]
    · have hdt : preperiod x < t := not_le.mp htd
      have hdp0 : preperiod (shift^[t] x) = 0 := by
        rw [preperiod_shift_iterate_eq hx t]; omega
      have hsh_eq : shift^[preperiod (shift^[t] x)] (shift^[t] x) =
          shift^[(i₀ + (t - preperiod x)) % canonPeriod S ⟦x⟧] (canonCycleBase S ⟦x⟧) := by
        rw [hdp0, Function.iterate_zero_apply]
        calc shift^[t] x
            = shift^[t - preperiod x + preperiod x] x := by rw [Nat.sub_add_cancel hdt.le]
          _ = shift^[t - preperiod x] (shift^[preperiod x] x) := Function.iterate_add_apply _ _ _ _
          _ = shift^[t - preperiod x] (shift^[i₀] (canonCycleBase S ⟦x⟧)) := by rw [hi₀_eq]
          _ = shift^[i₀ + (t - preperiod x)] (canonCycleBase S ⟦x⟧) := by
              rw [← Function.iterate_add_apply, add_comm]
          _ = shift^[(i₀ + (t - preperiod x)) % canonPeriod S ⟦x⟧] (canonCycleBase S ⟦x⟧) :=
              shift_iterate_mod_eq hper _
      have hidx_eq : cycleIdx (x := shift^[t] x) (shift^[preperiod (shift^[t] x)] (shift^[t] x)) =
          (i₀ + (t - preperiod x)) % canonPeriod S ⟦x⟧ := by
        rw [cycleIdx_congr_quot hqt]
        exact cycleIdx_eq_of_eq hx (Nat.mod_lt _ hp1) hsh_eq
      rw [hidx_eq]
      rcases hb (t - preperiod x) (by omega) with h1 | h2
      · left; rw [h1]
      · right; rw [h2]
  · have hdx_ge : W ≤ preperiod x := not_lt.mp hdx
    let m := preperiod x / W
    let q := preperiod x % W
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hW).mpr (by simpa using hdx_ge)
    have hq_lt : q < W := Nat.mod_lt _ hW
    have hdmq : preperiod x = m * W + q := by
      dsimp [m, q]; rw [mul_comm, Nat.div_add_mod]
    let v₁ := (1 + m, shift^[q] x, 0)
    let v₂ := if m = 1 then
      (0, canonCycleBase S ⟦x⟧,
        cycleBlockIdx W (canonPeriod S ⟦x⟧) (cycleIdx (x := x) (shift^[preperiod x] x)))
      else (1 + (m - 1), shift^[W + q] x, 0)
    refine ⟨v₁, v₂, fun t ht ↦ ?_⟩
    have hdt_eq : preperiod (shift^[t] x) = preperiod x - t := preperiod_shift_iterate_eq hx t
    by_cases htq : t ≤ q
    · left
      have hge : W ≤ preperiod (shift^[t] x) := by
        have := Nat.le_mul_of_pos_left W hm1
        rw [hdt_eq, hdmq]; omega
      have hsub_eq : preperiod x - t = (q - t) + m * W := by rw [hdmq]; omega
      have hdiv_eq : preperiod (shift^[t] x) / W = m := by
        rw [hdt_eq, hsub_eq, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod_eq : preperiod (shift^[t] x) % W = q - t := by
        rw [hdt_eq, hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      dsimp [tagP, v₁]
      rw [ite_eq_right (not_lt.mpr hge), hdiv_eq, hmod_eq,
        ← Function.iterate_add_apply, Nat.sub_add_cancel htq]
    · right
      have hqt : q < t := not_le.mp htq
      by_cases hm_eq : m = 1
      · have hlt : preperiod (shift^[t] x) < W := by
          rw [hdt_eq, hdmq, hm_eq, one_mul]; omega
        have hqt_cls : (⟦shift^[t] x⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦x⟧ :=
          Quotient.sound ⟨0, t, rfl⟩
        have hsh_eq : shift^[preperiod (shift^[t] x)] (shift^[t] x) = shift^[preperiod x] x := by
          have htle : t ≤ preperiod x := by rw [hdmq, hm_eq, one_mul]; omega
          rw [hdt_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel htle]
        have hidx_eq : cycleIdx (x := shift^[t] x)
            (shift^[preperiod (shift^[t] x)] (shift^[t] x)) =
            cycleIdx (x := x) (shift^[preperiod x] x) := by
          rw [hsh_eq, cycleIdx_congr_quot hqt_cls]
        dsimp [tagP, v₂]
        rw [ite_eq_left hm_eq, ite_eq_left hlt, hqt_cls, hidx_eq]
      · have hm2 : 2 ≤ m := by omega
        have hge : W ≤ preperiod (shift^[t] x) := by
          have := Nat.mul_le_mul_right W hm2
          rw [hdt_eq, hdmq]; omega
        have hmw : m * W = (m - 1) * W + W := by
          calc m * W = (m - 1 + 1) * W := by rw [Nat.sub_add_cancel hm1]
            _ = (m - 1) * W + W := by ring
        have hdt_rw : preperiod (shift^[t] x) = (W + q - t) + (m - 1) * W := by
          rw [hdt_eq, hdmq, hmw]; omega
        have hdiv_eq : preperiod (shift^[t] x) / W = m - 1 := by
          rw [hdt_rw, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod_eq : preperiod (shift^[t] x) % W = W + q - t := by
          rw [hdt_rw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp [tagP, v₂]
        rw [ite_eq_right hm_eq, ite_eq_right (not_lt.mpr hge), hdiv_eq, hmod_eq,
          ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

private lemma pathEDist_le_of_tagP_eq {W : ℕ} (hW : 1 ≤ W) {u v : ℕ → S}
    (hu : u ∈ shiftEventuallyPeriodicSet S) (hv : v ∈ shiftEventuallyPeriodicSet S)
    (heq : tagP W u = tagP W v) :
    (shiftFunctionalGraph S).pathEDist u v ≤ (6 * W : ℕ) := by
  by_cases hdu : preperiod u < W
  · have hdv : preperiod v < W := by
      by_contra hnot
      dsimp [tagP] at heq
      rw [ite_eq_left hdu, ite_eq_right hnot] at heq
      have h0 : (0 : ℕ) = 1 + preperiod v / W := congrArg Prod.fst heq
      exact Nat.zero_ne_add_one (preperiod v / W) (by simpa [add_comm] using h0)
    dsimp [tagP] at heq
    rw [ite_eq_left hdu, ite_eq_left hdv] at heq
    have hc_eq : canonCycleBase S ⟦u⟧ = canonCycleBase S ⟦v⟧ := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hq_eq : (⟦u⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦v⟧ := by
      calc ⟦u⟧ = ⟦canonCycleBase S ⟦u⟧⟧ := (canonCycleBase_spec hu).2.symm
        _ = ⟦canonCycleBase S ⟦v⟧⟧ := by rw [hc_eq]
        _ = ⟦v⟧ := (canonCycleBase_spec hv).2
    have hblk_eq :
        cycleBlockIdx W (canonPeriod S ⟦u⟧) (cycleIdx (x := u) (shift^[preperiod u] u)) =
        cycleBlockIdx W (canonPeriod S ⟦u⟧) (cycleIdx (x := v) (shift^[preperiod v] v)) := by
      have h := (Prod.mk.inj (Prod.mk.inj heq).2).2
      simpa only [hq_eq] using h
    have hqu : (⟦shift^[preperiod u] u⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦u⟧ :=
      Quotient.sound ⟨0, preperiod u, rfl⟩
    have hqv : (⟦shift^[preperiod v] v⟧ : Quotient (shiftTailEquivSetoid S)) = ⟦v⟧ :=
      Quotient.sound ⟨0, preperiod v, rfl⟩
    obtain ⟨hi_lt, hi_eq⟩ := cycleIdx_spec hu (shift_iterate_preperiod_mem_periodic hu) hqu
    obtain ⟨hj_lt, hj_eq⟩ := cycleIdx_spec hv (shift_iterate_preperiod_mem_periodic hv) hqv
    set i := cycleIdx (x := u) (shift^[preperiod u] u)
    set j := cycleIdx (x := v) (shift^[preperiod v] v)
    have hj_lt' : j < canonPeriod S ⟦u⟧ := by rw [hq_eq]; exact hj_lt
    obtain ⟨hij1, hij2⟩ := cycleBlockIdx_diff_le hW hi_lt hj_lt' hblk_eq
    have hcycle_dist : (shiftFunctionalGraph S).pathEDist
        (shift^[preperiod u] u) (shift^[preperiod v] v) ≤ ((2 * W : ℕ) : ℝ≥0∞) := by
      rw [pathEDist_shiftFunctionalGraph_le_iff, hi_eq, hj_eq, ← hc_eq]
      rcases le_total i j with hij | hji
      · refine ⟨j - i, 0, by omega, ?_⟩
        rw [Function.iterate_zero_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hij]
      · refine ⟨0, i - j, by omega, ?_⟩
        rw [Function.iterate_zero_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hji]
    have hu_dist : (shiftFunctionalGraph S).pathEDist u (shift^[preperiod u] u) ≤ (W : ℝ≥0∞) :=
      pathEDist_shiftFunctionalGraph_le_iff.mpr ⟨preperiod u, 0, by omega, rfl⟩
    have hv_dist : (shiftFunctionalGraph S).pathEDist (shift^[preperiod v] v) v ≤ (W : ℝ≥0∞) :=
      pathEDist_shiftFunctionalGraph_le_iff.mpr ⟨0, preperiod v, by omega, rfl⟩
    have htri : (shiftFunctionalGraph S).pathEDist u v ≤
        (shiftFunctionalGraph S).pathEDist u (shift^[preperiod u] u) +
          ((shiftFunctionalGraph S).pathEDist (shift^[preperiod u] u) (shift^[preperiod v] v) +
            (shiftFunctionalGraph S).pathEDist (shift^[preperiod v] v) v) :=
      ((shiftFunctionalGraph S).pathEDist_triangle u (shift^[preperiod u] u) v).trans
        (add_le_add le_rfl ((shiftFunctionalGraph S).pathEDist_triangle _ _ _))
    calc (shiftFunctionalGraph S).pathEDist u v
        ≤ (W : ℝ≥0∞) + (((2 * W : ℕ) : ℝ≥0∞) + (W : ℝ≥0∞)) :=
          htri.trans (add_le_add hu_dist (add_le_add hcycle_dist hv_dist))
      _ ≤ ((6 * W : ℕ) : ℝ≥0∞) := by norm_cast; omega
  · have hdv : ¬ preperiod v < W := by
      intro hlt
      dsimp [tagP] at heq
      rw [ite_eq_right hdu, ite_eq_left hlt] at heq
      have h0 : 1 + preperiod u / W = 0 := congrArg Prod.fst heq
      simp at h0
    dsimp [tagP] at heq
    rw [ite_eq_right hdu, ite_eq_right hdv] at heq
    have hsh : shift^[preperiod u % W] u = shift^[preperiod v % W] v :=
      (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hmu := Nat.mod_lt (preperiod u) hW
    have hmv := Nat.mod_lt (preperiod v) hW
    have hle : (shiftFunctionalGraph S).pathEDist u v ≤
        ((preperiod u % W + preperiod v % W : ℕ) : ℝ≥0∞) :=
      pathEDist_shiftFunctionalGraph_le_iff.mpr ⟨preperiod u % W, preperiod v % W, le_rfl, hsh⟩
    exact hle.trans (by norm_cast; omega)

/-- **Conley–Jackson–Marks–Seward–Tucker-Drob theorem (`[ConJacMarSewTuc20, Lemma 8.3]`)**:
for any finite standard Borel alphabet `S`, `(ℕ → S, (PiNat.shiftFunctionalGraph S).pathEDist)`
has Borel asymptotic dimension at most `1`. -/
theorem hasBorelAsymptoticDimLe_one_shiftFunctionalGraph [MeasurableSpace S]
    [StandardBorelSpace S] [Finite S] :
    HasBorelAsymptoticDimLe (shiftFunctionalGraph S).pathEDist 1 := by
  rw [hasBorelAsymptoticDimLe_iff_nat]
  intro r
  let W := 2 * r + 1
  have hW : 1 ≤ W := by omega
  obtain ⟨M, B, hM_meas, hM_ap, hM_spaced, hM_syn⟩ := exists_shift_forward_marker (S := S) W
  let A : Set (ℕ → S) := (shiftEventuallyPeriodicSet S)ᶜ
  let P : Set (ℕ → S) := shiftEventuallyPeriodicSet S
  have hP_meas : MeasurableSet P := measurableSet_shiftEventuallyPeriodicSet
  have hA_meas : MeasurableSet A := hP_meas.compl
  let μ : (ℕ → S) → (ℕ → S) := fun x ↦ shift^[firstHitIn M B x] x
  have hμ_meas : Measurable μ :=
    measurable_shift_iterate_of_le (measurable_firstHitIn hM_meas B) (fun _ ↦ firstHitIn_le)
  let F : Setoid (ℕ → S) :=
    { r := fun x y ↦ (x ∈ A ∧ y ∈ A ∧ μ (shift^[r] x) = μ (shift^[r] y)) ∨
        (x ∈ P ∧ y ∈ P ∧ tagP W (shift^[r] x) = tagP W (shift^[r] y))
      iseqv :=
        { refl := fun x ↦ by
            by_cases hx : x ∈ P
            · exact Or.inr ⟨hx, hx, rfl⟩
            · exact Or.inl ⟨hx, hx, rfl⟩
          symm := by
            rintro x y (⟨hx, hy, heq⟩ | ⟨hx, hy, heq⟩)
            · exact Or.inl ⟨hy, hx, heq.symm⟩
            · exact Or.inr ⟨hy, hx, heq.symm⟩
          trans := by
            rintro x y z (⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩) (⟨hy', hz, hyz⟩ | ⟨hy', hz, hyz⟩)
            · exact Or.inl ⟨hx, hz, hxy.trans hyz⟩
            · exact absurd hy' hy
            · exact absurd hy hy'
            · exact Or.inr ⟨hx, hz, hxy.trans hyz⟩ } }
  have hF_borel : F.IsBorel := by
    rw [Setoid.isBorel_iff]
    have heq : {p : (ℕ → S) × (ℕ → S) | F p.1 p.2} =
        (({p : (ℕ → S) × (ℕ → S) | p.1 ∈ A} ∩ {p : (ℕ → S) × (ℕ → S) | p.2 ∈ A}) ∩
          {p : (ℕ → S) × (ℕ → S) | μ (shift^[r] p.1) = μ (shift^[r] p.2)}) ∪
        {p : (ℕ → S) × (ℕ → S) |
          p.1 ∈ P ∧ p.2 ∈ P ∧ tagP W (shift^[r] p.1) = tagP W (shift^[r] p.2)} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, and_assoc]
      rfl
    rw [heq]
    have hA_part : MeasurableSet (({p : (ℕ → S) × (ℕ → S) | p.1 ∈ A} ∩
        {p : (ℕ → S) × (ℕ → S) | p.2 ∈ A}) ∩
        {p : (ℕ → S) × (ℕ → S) | μ (shift^[r] p.1) = μ (shift^[r] p.2)}) := by
      refine ((measurable_fst hA_meas).inter (measurable_snd hA_meas)).inter ?_
      have hμr : Measurable (fun x : ℕ → S ↦ μ (shift^[r] x)) :=
        hμ_meas.comp (measurable_shift_iterate r)
      exact (hμr.comp measurable_fst).measurableSet_eq_of_standardBorel (hμr.comp measurable_snd)
    have hP_cnt : {p : (ℕ → S) × (ℕ → S) |
        p.1 ∈ P ∧ p.2 ∈ P ∧ tagP W (shift^[r] p.1) = tagP W (shift^[r] p.2)}.Countable :=
      (countable_shiftEventuallyPeriodicSet.prod countable_shiftEventuallyPeriodicSet).mono
        fun _ h ↦ And.intro h.1 h.2.1
    exact hA_part.union hP_cnt.measurableSet
  let D := max (2 * r + 2 * B) (2 * r + 6 * W)
  refine ⟨F, hF_borel, D, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases hxy with ⟨hxA, hyA, heq⟩ | ⟨hxP, hyP, heq⟩
    · have h1 : shift^[r + firstHitIn M B (shift^[r] x)] x =
          shift^[r + firstHitIn M B (shift^[r] y)] y := by
        rw [add_comm r _, Function.iterate_add_apply, add_comm r _, Function.iterate_add_apply]
        exact heq
      have hb1 : firstHitIn M B (shift^[r] x) ≤ B := firstHitIn_le
      have hb2 : firstHitIn M B (shift^[r] y) ≤ B := firstHitIn_le
      exact (pathEDist_shiftFunctionalGraph_le_iff.mpr
        ⟨r + firstHitIn M B (shift^[r] x), r + firstHitIn M B (shift^[r] y),
          le_trans (by omega) (le_max_left (2 * r + 2 * B) (2 * r + 6 * W)), h1⟩)
    · have huP : shift^[r] x ∈ P := mem_shiftEventuallyPeriodicSet_iterate_iff.mpr hxP
      have hvP : shift^[r] y ∈ P := mem_shiftEventuallyPeriodicSet_iterate_iff.mpr hyP
      have hmid := pathEDist_le_of_tagP_eq hW huP hvP heq
      have hx_dist : (shiftFunctionalGraph S).pathEDist x (shift^[r] x) ≤ (r : ℝ≥0∞) :=
        pathEDist_shiftFunctionalGraph_le_iff.mpr ⟨r, 0, by omega, rfl⟩
      have hy_dist : (shiftFunctionalGraph S).pathEDist (shift^[r] y) y ≤ (r : ℝ≥0∞) :=
        pathEDist_shiftFunctionalGraph_le_iff.mpr ⟨0, r, by omega, rfl⟩
      have htri : (shiftFunctionalGraph S).pathEDist x y ≤
          (shiftFunctionalGraph S).pathEDist x (shift^[r] x) +
            ((shiftFunctionalGraph S).pathEDist (shift^[r] x) (shift^[r] y) +
              (shiftFunctionalGraph S).pathEDist (shift^[r] y) y) :=
        ((shiftFunctionalGraph S).pathEDist_triangle x (shift^[r] x) y).trans
          (add_le_add le_rfl ((shiftFunctionalGraph S).pathEDist_triangle _ _ _))
      calc (shiftFunctionalGraph S).pathEDist x y
          ≤ (r : ℝ≥0∞) + (((6 * W : ℕ) : ℝ≥0∞) + (r : ℝ≥0∞)) :=
            htri.trans (add_le_add hx_dist (add_le_add hmid hy_dist))
        _ ≤ (D : ℝ≥0∞) := by
            norm_cast
            dsimp only [D]
            exact (show r + (6 * W + r) = 2 * r + 6 * W by omega).symm ▸
              le_max_right (2 * r + 2 * B) (2 * r + 6 * W)
  · rw [meetsAtMostClasses_iff]
    have hball_shift : ∀ y ∈ rhoBall (shiftFunctionalGraph S).pathEDist x (r : ℝ≥0∞),
        ∃ t : ℕ, t < W ∧ shift^[r] y = shift^[t] x := by
      intro y hy
      rw [mem_rhoBall_iff] at hy
      have hy' : (shiftFunctionalGraph S).pathEDist x y ≤ (r : ℕ) := hy
      obtain ⟨a, b, hab, heq⟩ := pathEDist_shiftFunctionalGraph_le_iff.mp hy'
      refine ⟨r - b + a, by omega, ?_⟩
      calc shift^[r] y = shift^[r - b + b] y := by rw [Nat.sub_add_cancel (by omega)]
        _ = shift^[r - b] (shift^[b] y) := Function.iterate_add_apply _ _ _ _
        _ = shift^[r - b] (shift^[a] x) := by rw [← heq]
        _ = shift^[r - b + a] x := (Function.iterate_add_apply _ _ _ _).symm
    by_cases hxP : x ∈ P
    · obtain ⟨v₁, v₂, hv⟩ := tagP_arc_at_most_two hW hxP
      let C₁ := {z : ℕ → S | z ∈ P ∧ tagP W (shift^[r] z) = v₁}
      let C₂ := {z : ℕ → S | z ∈ P ∧ tagP W (shift^[r] z) = v₂}
      have hsub : classesMeeting F (rhoBall (shiftFunctionalGraph S).pathEDist x (r : ℝ≥0∞)) ⊆
          ({C₁, C₂} : Set (Set (ℕ → S))) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyP : y ∈ P := by
          obtain ⟨a, b, _, heq⟩ := pathEDist_shiftFunctionalGraph_le_iff.mp (mem_rhoBall_iff.mp hy)
          exact (mem_shiftEventuallyPeriodicSet_of_shiftTailEquiv ⟨a, b, heq⟩).mp hxP
        obtain ⟨t, ht, hsh⟩ := hball_shift y hy
        rcases hv t ht with h1 | h2
        · refine Or.inl (Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
          · rcases hz with ⟨hyA, _, _⟩ | ⟨_, hzP, htag⟩
            · exact absurd hyP hyA
            · exact ⟨hzP, htag.symm.trans (hsh ▸ h1)⟩
          · exact Or.inr ⟨hyP, hz.1, (hsh ▸ h1).trans hz.2.symm⟩
        · refine Or.inr (Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
          · rcases hz with ⟨hyA, _, _⟩ | ⟨_, hzP, htag⟩
            · exact absurd hyP hyA
            · exact ⟨hzP, htag.symm.trans (hsh ▸ h2)⟩
          · exact Or.inr ⟨hyP, hz.1, (hsh ▸ h2).trans hz.2.symm⟩
      calc (classesMeeting F (rhoBall (shiftFunctionalGraph S).pathEDist x (r : ℝ≥0∞))).encard
          ≤ ({C₁, C₂} : Set (Set (ℕ → S))).encard := encard_le_encard hsub
        _ ≤ 2 := (encard_insert_le _ _).trans (by simp; norm_num)
    · have hxA : x ∈ A := hxP
      let u₁ := μ x
      let u₂ := μ (shift^[W] x)
      let C₁ := {z : ℕ → S | z ∈ A ∧ μ (shift^[r] z) = u₁}
      let C₂ := {z : ℕ → S | z ∈ A ∧ μ (shift^[r] z) = u₂}
      have hμ_arc : ∀ t : ℕ, t < W → μ (shift^[t] x) = u₁ ∨ μ (shift^[t] x) = u₂ := by
        intro t ht
        have hk₁ : shift^[firstHitIn M B x] x ∈ M := shift_iterate_firstHitIn_mem (hM_syn x hxA)
        by_cases hle : t ≤ firstHitIn M B x
        · left
          have hmin : ∀ j < firstHitIn M B x - t, shift^[j] (shift^[t] x) ∉ M := fun j hj ↦ by
            rw [← Function.iterate_add_apply]
            exact notMem_of_lt_firstHitIn (M := M) (B := B) (x := x) (by omega)
          have hhit_eq : firstHitIn M B (shift^[t] x) = firstHitIn M B x - t :=
            firstHitIn_eq_of_mem_of_lt_notMem
              ((Nat.sub_le _ t).trans (firstHitIn_le (M := M) (B := B) (x := x)))
              (by rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle]) hmin
          dsimp [μ, u₁]
          rw [hhit_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        · right
          have hlt : firstHitIn M B x < t := not_le.mp hle
          have hno_between : ∀ k : ℕ, t ≤ k → k < W → shift^[k] x ∉ M := fun k htk hkW hmem ↦
            hM_spaced (shift^[firstHitIn M B x] x) hk₁ (k - firstHitIn M B x)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (by rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)])
          have hxtW : shift^[W] x ∉ shiftEventuallyPeriodicSet S := by
            rwa [mem_shiftEventuallyPeriodicSet_iterate_iff]
          have hhitW : shift^[firstHitIn M B (shift^[W] x)] (shift^[W] x) ∈ M :=
            shift_iterate_firstHitIn_mem (hM_syn (shift^[W] x) hxtW)
          have hhit_t : firstHitIn M B (shift^[t] x) = firstHitIn M B (shift^[W] x) + (W - t) := by
            have hle_B : firstHitIn M B (shift^[t] x) ≤ B := firstHitIn_le
            have htx_ap : shift^[t] x ∉ shiftEventuallyPeriodicSet S := by
              rwa [mem_shiftEventuallyPeriodicSet_iterate_iff]
            have hmem_t : shift^[firstHitIn M B (shift^[t] x)] (shift^[t] x) ∈ M :=
              shift_iterate_firstHitIn_mem (hM_syn (shift^[t] x) htx_ap)
            have hge_Wt : W - t ≤ firstHitIn M B (shift^[t] x) := by
              by_contra hlt_Wt
              exact hno_between (firstHitIn M B (shift^[t] x) + t) (Nat.le_add_left _ _)
                (by omega) (by rwa [Function.iterate_add_apply])
            have hmin_W : ∀ j < firstHitIn M B (shift^[t] x) - (W - t),
                shift^[j] (shift^[W] x) ∉ M := fun j hj ↦ by
              have hnot := notMem_of_lt_firstHitIn (M := M) (B := B)
                (x := shift^[t] x) (j := j + (W - t)) (by omega)
              rwa [← Function.iterate_add_apply,
                show j + (W - t) + t = j + W by omega, Function.iterate_add_apply] at hnot
            have hhitW_eq : firstHitIn M B (shift^[W] x) = firstHitIn M B (shift^[t] x) - (W - t) :=
              firstHitIn_eq_of_mem_of_lt_notMem ((Nat.sub_le _ (W - t)).trans hle_B)
                (by
                  rw [← Function.iterate_add_apply,
                    show firstHitIn M B (shift^[t] x) - (W - t) + W =
                      firstHitIn M B (shift^[t] x) + t by omega, Function.iterate_add_apply]
                  exact hmem_t) hmin_W
            omega
          dsimp [μ, u₂]
          rw [hhit_t, ← Function.iterate_add_apply,
            show firstHitIn M B (shift^[W] x) + (W - t) + t =
              firstHitIn M B (shift^[W] x) + W by omega, Function.iterate_add_apply]
      have hsub : classesMeeting F (rhoBall (shiftFunctionalGraph S).pathEDist x (r : ℝ≥0∞)) ⊆
          ({C₁, C₂} : Set (Set (ℕ → S))) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyA : y ∈ A := by
          obtain ⟨a, b, _, heq⟩ := pathEDist_shiftFunctionalGraph_le_iff.mp (mem_rhoBall_iff.mp hy)
          intro hyP
          exact hxA ((mem_shiftEventuallyPeriodicSet_of_shiftTailEquiv ⟨a, b, heq⟩).mpr hyP)
        obtain ⟨t, ht, hsh⟩ := hball_shift y hy
        rcases hμ_arc t ht with h1 | h2
        · refine Or.inl (Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
          · rcases hz with ⟨_, hzA, heq⟩ | ⟨hyP, _, _⟩
            · exact ⟨hzA, heq.symm.trans (hsh ▸ h1)⟩
            · exact absurd hyP hyA
          · exact Or.inl ⟨hyA, hz.1, (hsh ▸ h1).trans hz.2.symm⟩
        · refine Or.inr (Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
          · rcases hz with ⟨_, hzA, heq⟩ | ⟨hyP, _, _⟩
            · exact ⟨hzA, heq.symm.trans (hsh ▸ h2)⟩
            · exact absurd hyP hyA
          · exact Or.inl ⟨hyA, hz.1, (hsh ▸ h2).trans hz.2.symm⟩
      calc (classesMeeting F (rhoBall (shiftFunctionalGraph S).pathEDist x (r : ℝ≥0∞))).encard
          ≤ ({C₁, C₂} : Set (Set (ℕ → S))).encard := encard_le_encard hsub
        _ ≤ 2 := (encard_insert_le _ _).trans (by simp; norm_num)

end AsymptoticDimensionOne

section ShiftTailHyperfiniteness

private lemma isHyperfiniteBorel_shiftTailEquivSetoid_bool :
    (shiftTailEquivSetoid Bool).IsHyperfiniteBorel := by
  let P : Set (ℕ → Bool) := shiftEventuallyPeriodicSet Bool
  let A : Set (ℕ → Bool) := Pᶜ
  have hP_meas : MeasurableSet P := measurableSet_shiftEventuallyPeriodicSet
  have hA_meas : MeasurableSet A := hP_meas.compl
  have hP_inv : ∀ ⦃x y : ℕ → Bool⦄, shiftTailEquivSetoid Bool x y → (x ∈ P ↔ y ∈ P) :=
    fun _ _ hxy ↦ mem_shiftEventuallyPeriodicSet_of_shiftTailEquiv hxy
  have hP_hyp :
      ((shiftTailEquivSetoid Bool).comap (Subtype.val : P → ℕ → Bool)).IsHyperfiniteBorel := by
    have hcntP : Countable P := countable_shiftEventuallyPeriodicSet.to_subtype
    have hE_cnt :
        ((shiftTailEquivSetoid Bool).comap (Subtype.val : P → ℕ → Bool)).IsCountableBorel :=
      isCountableBorel_shiftTailEquivSetoid.subtype P
    have hE_smooth : ((shiftTailEquivSetoid Bool).comap (Subtype.val : P → ℕ → Bool)).IsSmooth :=
      Setoid.isSmooth_of_countable_quotient fun x ↦ hE_cnt.isBorel.measurableSet_equivClass x
    exact hE_smooth.isHyperfiniteBorel hE_cnt
  have hA_hyp :
      ((shiftTailEquivSetoid Bool).comap (Subtype.val : A → ℕ → Bool)).IsHyperfiniteBorel := by
    have hstep : ∀ (n : ℕ) (p : Σ' M : Set (ℕ → Bool),
        {B : ℕ // MeasurableSet M ∧ M ⊆ A ∧
          (∀ x ∉ P, ∃ k ≤ B, shift^[k] x ∈ M)}),
        Σ' M' : Set (ℕ → Bool), {B' : ℕ // MeasurableSet M' ∧ M' ⊆ p.1 ∧
          (∀ x ∈ M', ∀ k ∈ Finset.Icc 1 (n + 1), shift^[k] x ∉ M') ∧
          (∀ x ∉ P, ∃ k ≤ B', shift^[k] x ∈ M')} := by
      intro n ⟨M, B, hMm, hMA, hMsyn⟩
      have hex := exists_forward_marker_of_base hMm hMA hMsyn (n + 1)
      exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
        Classical.choose_spec (Classical.choose_spec hex)⟩
    let seq : ℕ → Σ' M : Set (ℕ → Bool), {B : ℕ // MeasurableSet M ∧ M ⊆ A ∧
        (∀ x ∉ P, ∃ k ≤ B, shift^[k] x ∈ M)} :=
      Nat.rec ⟨A, 0, hA_meas, Subset.refl _, fun _ hx ↦ ⟨0, le_rfl, hx⟩⟩ fun n p ↦
        ⟨(hstep n p).1, (hstep n p).2.val, (hstep n p).2.property.1,
          (hstep n p).2.property.2.1.trans p.2.property.2.1, (hstep n p).2.property.2.2.2⟩
    let M : ℕ → Set (ℕ → Bool) := fun n ↦ (seq n).1
    let B : ℕ → ℕ := fun n ↦ (seq n).2.val
    have hM_meas : ∀ n : ℕ, MeasurableSet (M n) := fun n ↦ (seq n).2.property.1
    have hM_sub_A : ∀ n : ℕ, M n ⊆ A := fun n ↦ (seq n).2.property.2.1
    have hM_syn : ∀ (n : ℕ) (x : ℕ → Bool), x ∉ P → ∃ k ≤ B n, shift^[k] x ∈ M n :=
      fun n ↦ (seq n).2.property.2.2
    have hM_succ_sub : ∀ n : ℕ, M (n + 1) ⊆ M n := fun n ↦ (hstep n (seq n)).2.property.2.1
    have hM_anti : ∀ {m n : ℕ}, m ≤ n → M n ⊆ M m := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.refl _
      | step _ ih => exact (hM_succ_sub _).trans ih
    have hM_spaced : ∀ (n : ℕ) (x : ℕ → Bool), x ∈ M (n + 1) →
        ∀ k ∈ Finset.Icc 1 (n + 1), shift^[k] x ∉ M (n + 1) :=
      fun n ↦ (hstep n (seq n)).2.property.2.2.1
    let M_inf : Set (ℕ → Bool) := ⋂ n : ℕ, M n
    have hMinf_meas : MeasurableSet M_inf := MeasurableSet.iInter hM_meas
    have hMinf_one : ∀ (x : ℕ → Bool), x ∈ M_inf → ∀ k : ℕ, 1 ≤ k → shift^[k] x ∉ M_inf := by
      intro x hx k hk hmem
      have hx' : x ∈ M k := Set.mem_iInter.mp hx k
      have hk' : shift^[k] x ∈ M k := Set.mem_iInter.mp hmem k
      rcases k with _ | k'
      · omega
      · exact hM_spaced k' x hx' (k' + 1) (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hk'
    let N : ℕ → Set (ℕ → Bool) := fun n ↦ M n \ M_inf
    have hN_meas : ∀ n : ℕ, MeasurableSet (N n) := fun n ↦ (hM_meas n).diff hMinf_meas
    have hN_anti : ∀ n : ℕ, N (n + 1) ⊆ N n := fun n _ h ↦ ⟨hM_succ_sub n h.1, h.2⟩
    have hN_inter_empty : (⋂ n : ℕ, N n) = ∅ := by
      ext x
      simp only [N, M_inf, mem_iInter, mem_sdiff, mem_empty_iff_false, iff_false]
      exact fun h ↦ (h 0).2 fun n ↦ (h n).1
    have hN_syn : ∀ (n : ℕ) (x : ℕ → Bool), x ∉ P → ∃ k ≤ 2 * B n + 1, shift^[k] x ∈ N n := by
      intro n x hx
      obtain ⟨k, hk, hmem⟩ := hM_syn n x hx
      by_cases hinf : shift^[k] x ∈ M_inf
      · have hsx : shift^[k + 1] x ∉ P := by rwa [mem_shiftEventuallyPeriodicSet_iterate_iff]
        obtain ⟨m, hm, hmem2⟩ := hM_syn n (shift^[k + 1] x) hsx
        refine ⟨m + (k + 1), by omega, ?_⟩
        rw [Function.iterate_add_apply]
        refine ⟨hmem2, fun hinf2 ↦ ?_⟩
        apply hMinf_one (shift^[k] x) hinf (m + 1) (by omega)
        rw [← Function.iterate_add_apply, show m + 1 + k = m + (k + 1) by omega,
          Function.iterate_add_apply]
        exact hinf2
      · exact ⟨k, by omega, hmem, hinf⟩
    let μ : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun n x ↦ shift^[firstHitIn (N n) (2 * B n + 1) x] x
    have hμ_meas : ∀ n : ℕ, Measurable (μ n) := fun n ↦
      measurable_shift_iterate_of_le (measurable_firstHitIn (hN_meas n) (2 * B n + 1))
        (fun _ ↦ firstHitIn_le)
    let F : ℕ → Setoid A := fun n ↦
      { r := fun x y ↦ μ n x.val = μ n y.val
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
    have : StandardBorelSpace A := (MeasurableEmbedding.subtypeVal hA_meas).standardBorel
    have hE_cnt :
        ((shiftTailEquivSetoid Bool).comap (Subtype.val : A → ℕ → Bool)).IsCountableBorel :=
      isCountableBorel_shiftTailEquivSetoid.subtype A
    refine Setoid.IsHyperfiniteBorel.of_exists_isSmooth hE_cnt (F := F) ?_ ?_ ?_
    · intro n
      rw [Setoid.isSmooth_iff]
      exact ⟨fun x ↦ μ n x.val, (hμ_meas n).comp measurable_subtypeVal, fun _ _ ↦ Iff.rfl⟩
    · intro n x y hxy
      change μ (n + 1) x.val = μ (n + 1) y.val
      change μ n x.val = μ n y.val at hxy
      have hx_hit : ∀ {z : A},
          μ (n + 1) z.val = μ (n + 1) (μ n z.val) := by
        intro z
        have hz_ap : μ n z.val ∉ P := by
          dsimp [μ]; rw [mem_shiftEventuallyPeriodicSet_iterate_iff]; exact z.property
        have hn1 : shift^[firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) (μ n z.val)] (μ n z.val) ∈
            N (n + 1) :=
          shift_iterate_firstHitIn_mem (hN_syn (n + 1) (μ n z.val) hz_ap)
        have hsum_in : shift^[firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) (μ n z.val) +
            firstHitIn (N n) (2 * B n + 1) z.val] z.val ∈ N (n + 1) := by
          rwa [Function.iterate_add_apply]
        have hsum_le : firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) (μ n z.val) +
            firstHitIn (N n) (2 * B n + 1) z.val ≤ 2 * B (n + 1) + 1 := by
          have hle_z : firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) z.val ≤ 2 * B (n + 1) + 1 :=
            firstHitIn_le
          have hmem_z : shift^[firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) z.val] z.val ∈ N (n +
              1) :=
            shift_iterate_firstHitIn_mem (hN_syn (n + 1) z.val z.property)
          have hge : firstHitIn (N n) (2 * B n + 1) z.val ≤
              firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) z.val := by
            by_contra hlt
            exact notMem_of_lt_firstHitIn (not_le.mp hlt) (hN_anti n hmem_z)
          have hmem_sub : shift^[firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) z.val -
              firstHitIn (N n) (2 * B n + 1) z.val] (μ n z.val) ∈ N (n + 1) := by
            dsimp [μ]
            rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
          have hle_hit : firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) (μ n z.val) ≤
              firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) z.val -
              firstHitIn (N n) (2 * B n + 1) z.val := by
            by_contra hlt
            exact notMem_of_lt_firstHitIn (not_le.mp hlt) hmem_sub
          omega
        have hmin : ∀ j < firstHitIn (N (n + 1)) (2 * B (n + 1) + 1) (μ n z.val) +
            firstHitIn (N n) (2 * B n + 1) z.val, shift^[j] z.val ∉ N (n + 1) := by
          intro j hj hmem_j
          by_cases hlt_n : j < firstHitIn (N n) (2 * B n + 1) z.val
          · exact notMem_of_lt_firstHitIn hlt_n (hN_anti n hmem_j)
          · have hge_n : firstHitIn (N n) (2 * B n + 1) z.val ≤ j := not_lt.mp hlt_n
            have hnot := notMem_of_lt_firstHitIn (M := N (n + 1)) (B := 2 * B (n + 1) + 1)
              (x := μ n z.val) (j := j - firstHitIn (N n) (2 * B n + 1) z.val) (by omega)
            apply hnot
            dsimp [μ]
            rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hge_n]
        have hhit_eq := firstHitIn_eq_of_mem_of_lt_notMem hsum_le hsum_in hmin
        dsimp [μ]
        rw [hhit_eq, Function.iterate_add_apply]
      rw [hx_hit (z := x), hx_hit (z := y), hxy]
    · intro x y
      constructor
      · rintro ⟨a, b, hab⟩
        let S₀ : Set (ℕ → Bool) :=
          {z : ℕ → Bool | ∃ k < a, shift^[k] x.val = z} ∪
          {z : ℕ → Bool | ∃ k < b, shift^[k] y.val = z}
        have hS₀_fin : S₀.Finite :=
          ((Set.finite_lt_nat a).image (fun k ↦ shift^[k] x.val)).union
            ((Set.finite_lt_nat b).image (fun k ↦ shift^[k] y.val))
        have hnot_in : ∀ z ∈ S₀, ∃ n : ℕ, z ∉ N n := by
          intro z _
          by_contra hall
          push Not at hall
          have hmem_empty : z ∈ ⋂ n : ℕ, N n := Set.mem_iInter.mpr hall
          rw [hN_inter_empty] at hmem_empty
          exact hmem_empty
        choose n_of hn_of using fun z : S₀ ↦ hnot_in z.val z.property
        classical
        let n := hS₀_fin.toFinset.sup fun z ↦
          if hz : z ∈ S₀ then n_of ⟨z, hz⟩ else 0
        have hS₀_not_N : ∀ z ∈ S₀, z ∉ N n := by
          intro z hz hmem
          have hle : n_of ⟨z, hz⟩ ≤ n := by
            have h1 := Finset.le_sup (f := fun z ↦ if hz : z ∈ S₀ then n_of ⟨z, hz⟩ else 0)
              (hS₀_fin.mem_toFinset.mpr hz)
            simpa [hz] using h1
          have hmono : N n ⊆ N (n_of ⟨z, hz⟩) := fun w hw ↦
            ⟨hM_anti hle hw.1, hw.2⟩
          exact hn_of ⟨z, hz⟩ (hmono hmem)
        have hhit_x : firstHitIn (N n) (2 * B n + 1) x.val =
            firstHitIn (N n) (2 * B n + 1) (shift^[a] x.val) + a := by
          have hle_x : firstHitIn (N n) (2 * B n + 1) x.val ≤ 2 * B n + 1 := firstHitIn_le
          have hmem_x : shift^[firstHitIn (N n) (2 * B n + 1) x.val] x.val ∈ N n :=
            shift_iterate_firstHitIn_mem (hN_syn n x.val x.property)
          have ha_le : a ≤ firstHitIn (N n) (2 * B n + 1) x.val := by
            by_contra hlt
            exact hS₀_not_N _ (Or.inl ⟨_, not_le.mp hlt, rfl⟩) hmem_x
          have hmin_w : ∀ j < firstHitIn (N n) (2 * B n + 1) x.val - a,
              shift^[j] (shift^[a] x.val) ∉ N n := fun j hj ↦ by
            rw [← Function.iterate_add_apply]
            exact notMem_of_lt_firstHitIn (M := N n) (B := 2 * B n + 1) (by omega)
          have hhit_w_eq : firstHitIn (N n) (2 * B n + 1) (shift^[a] x.val) =
              firstHitIn (N n) (2 * B n + 1) x.val - a :=
            firstHitIn_eq_of_mem_of_lt_notMem
              ((Nat.sub_le _ a).trans (firstHitIn_le (B := 2 * B n + 1)))
              (by rwa [← Function.iterate_add_apply, Nat.sub_add_cancel ha_le]) hmin_w
          omega
        have hhit_y : firstHitIn (N n) (2 * B n + 1) y.val =
            firstHitIn (N n) (2 * B n + 1) (shift^[b] y.val) + b := by
          have hle_y : firstHitIn (N n) (2 * B n + 1) y.val ≤ 2 * B n + 1 := firstHitIn_le
          have hmem_y : shift^[firstHitIn (N n) (2 * B n + 1) y.val] y.val ∈ N n :=
            shift_iterate_firstHitIn_mem (hN_syn n y.val y.property)
          have hb_le : b ≤ firstHitIn (N n) (2 * B n + 1) y.val := by
            by_contra hlt
            exact hS₀_not_N _ (Or.inr ⟨_, not_le.mp hlt, rfl⟩) hmem_y
          have hmin_w : ∀ j < firstHitIn (N n) (2 * B n + 1) y.val - b,
              shift^[j] (shift^[b] y.val) ∉ N n := fun j hj ↦ by
            rw [← Function.iterate_add_apply]
            exact notMem_of_lt_firstHitIn (M := N n) (B := 2 * B n + 1) (by omega)
          have hhit_w_eq : firstHitIn (N n) (2 * B n + 1) (shift^[b] y.val) =
              firstHitIn (N n) (2 * B n + 1) y.val - b :=
            firstHitIn_eq_of_mem_of_lt_notMem
              ((Nat.sub_le _ b).trans (firstHitIn_le (B := 2 * B n + 1)))
              (by rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hb_le]) hmin_w
          omega
        refine ⟨n, ?_⟩
        change μ n x.val = μ n y.val
        dsimp [μ]
        rw [hhit_x, hhit_y, Function.iterate_add_apply, Function.iterate_add_apply, hab]
      · rintro ⟨n, heq⟩
        exact ⟨firstHitIn (N n) (2 * B n + 1) x.val, firstHitIn (N n) (2 * B n + 1) y.val, heq⟩
  exact Setoid.IsHyperfiniteBorel.of_compl_cover hP_meas hP_inv hP_hyp hA_hyp

private noncomputable def cumLen {S : Type*} (e : S → ℕ) (x : ℕ → S) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (e (x i) + 1)

private lemma cumLen_zero {S : Type*} (e : S → ℕ) (x : ℕ → S) : cumLen e x 0 = 0 := rfl

private lemma cumLen_succ {S : Type*} (e : S → ℕ) (x : ℕ → S) (n : ℕ) :
    cumLen e x (n + 1) = cumLen e x n + (e (x n) + 1) := by
  simp [cumLen, Finset.sum_range_succ]

private lemma cumLen_mono {S : Type*} (e : S → ℕ) (x : ℕ → S) : Monotone (cumLen e x) :=
  monotone_nat_of_le_succ fun n ↦ by rw [cumLen_succ]; exact Nat.le_add_right _ _

private lemma cumLen_ge {S : Type*} (e : S → ℕ) (x : ℕ → S) (n : ℕ) : n ≤ cumLen e x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [cumLen_succ]; omega

private lemma cumLen_shift {S : Type*} (e : S → ℕ) (x : ℕ → S) (k j : ℕ) :
    cumLen e x (k + j) = cumLen e x k + cumLen e (shift^[k] x) j := by
  induction j with
  | zero => simp [cumLen_zero]
  | succ j ih =>
    rw [← add_assoc, cumLen_succ, cumLen_succ, ih, shift_iterate_apply, add_comm j k]
    ring

private noncomputable def unaryBlockIdx {S : Type*} (e : S → ℕ) (x : ℕ → S) (m : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (⟨m, by have := cumLen_ge e x (m + 1); omega⟩ :
    ∃ k : ℕ, m < cumLen e x (k + 1))

private noncomputable def unaryEncode {S : Type*} (e : S → ℕ) (x : ℕ → S) (m : ℕ) : Bool :=
  decide (m + 1 = cumLen e x (unaryBlockIdx e x m + 1))

private lemma unaryEncode_cumLen_pred {S : Type*} (e : S → ℕ) (x : ℕ → S) (k : ℕ) :
    unaryEncode e x (cumLen e x (k + 1) - 1) = true := by
  classical
  have hk_pos : 1 ≤ cumLen e x (k + 1) := by rw [cumLen_succ]; omega
  have hlt_k : cumLen e x (k + 1) - 1 < cumLen e x (k + 1) := by omega
  have hex : ∃ j : ℕ, cumLen e x (k + 1) - 1 < cumLen e x (j + 1) := ⟨k, hlt_k⟩
  have hlt : ∀ j < k, ¬ (cumLen e x (k + 1) - 1 < cumLen e x (j + 1)) := by
    intro j hj h
    have hle : cumLen e x (j + 1) ≤ cumLen e x k := (cumLen_mono e x) hj
    have hk_succ : cumLen e x k + 1 ≤ cumLen e x (k + 1) := by rw [cumLen_succ]; omega
    omega
  have hmin : unaryBlockIdx e x (cumLen e x (k + 1) - 1) ≤ k :=
    @Nat.find_min' (fun j ↦ cumLen e x (k + 1) - 1 < cumLen e x (j + 1))
      (Classical.decPred _) _ k hlt_k
  have hge : k ≤ unaryBlockIdx e x (cumLen e x (k + 1) - 1) := by
    by_contra hlt'
    exact hlt _ (not_le.mp hlt')
      (@Nat.find_spec (fun j ↦ cumLen e x (k + 1) - 1 < cumLen e x (j + 1))
        (Classical.decPred _) _)
  have hidx : unaryBlockIdx e x (cumLen e x (k + 1) - 1) = k := le_antisymm hmin hge
  dsimp [unaryEncode]
  rw [hidx, decide_eq_true_iff]
  omega

private lemma unaryEncode_eq_true_iff {S : Type*} (e : S → ℕ) (x : ℕ → S) (m : ℕ) :
    unaryEncode e x m = true ↔ ∃ k : ℕ, m + 1 = cumLen e x (k + 1) := by
  constructor
  · intro h
    dsimp [unaryEncode] at h
    exact ⟨unaryBlockIdx e x m, of_decide_eq_true h⟩
  · rintro ⟨k, hk⟩
    have hm : m = cumLen e x (k + 1) - 1 := by omega
    rw [hm]
    exact unaryEncode_cumLen_pred e x k

private lemma unaryEncode_shift {S : Type*} (e : S → ℕ) (x : ℕ → S) (k : ℕ) :
    shift^[cumLen e x k] (unaryEncode e x) = unaryEncode e (shift^[k] x) := by
  ext m
  have hiff : ∀ z : ℕ → Bool, ∀ w : ℕ → Bool, (z m = true ↔ w m = true) → z m = w m :=
    fun z w h ↦ by cases hz : z m <;> cases hw : w m <;> simp_all
  refine hiff _ _ ?_
  rw [shift_iterate_apply, unaryEncode_eq_true_iff, unaryEncode_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hj_ge : k ≤ j := by
      by_contra hlt
      have hlt' : j + 1 ≤ k := Nat.lt_iff_add_one_le.mp (not_le.mp hlt)
      have h1 : cumLen e x (j + 1) ≤ cumLen e x k := (cumLen_mono e x) hlt'
      omega
    refine ⟨j - k, ?_⟩
    have hsum : cumLen e x (k + (j - k + 1)) = cumLen e x (j + 1) := by
      congr 1; omega
    rw [← hsum, cumLen_shift] at hj
    omega
  · rintro ⟨j, hj⟩
    refine ⟨k + j, ?_⟩
    have hsum : cumLen e x (k + (j + 1)) = cumLen e x k + cumLen e (shift^[k] x) (j + 1) :=
      cumLen_shift e x k (j + 1)
    rw [show k + j + 1 = k + (j + 1) by omega, hsum, ← hj]
    omega

private lemma unaryEncode_injective {S : Type*} {e : S → ℕ} (he : Injective e) :
    Injective (unaryEncode e) := by
  have hx0 : ∀ x y : ℕ → S, unaryEncode e x = unaryEncode e y → x 0 = y 0 := by
    intro x y heq
    have h0x : unaryEncode e x (e (x 0)) = true := by
      simpa [cumLen_succ, cumLen_zero] using unaryEncode_cumLen_pred e x 0
    have h0y : unaryEncode e y (e (y 0)) = true := by
      simpa [cumLen_succ, cumLen_zero] using unaryEncode_cumLen_pred e y 0
    obtain ⟨kx, hkx⟩ := (unaryEncode_eq_true_iff e y (e (x 0))).mp (heq ▸ h0x)
    obtain ⟨ky, hky⟩ := (unaryEncode_eq_true_iff e x (e (y 0))).mp (heq.symm ▸ h0y)
    have hle1 : e (y 0) + 1 ≤ cumLen e y (kx + 1) := by
      have h := (cumLen_mono e y) (Nat.succ_le_succ (Nat.zero_le kx))
      rw [cumLen_succ, cumLen_zero, zero_add] at h
      exact h
    have hle2 : e (x 0) + 1 ≤ cumLen e x (ky + 1) := by
      have h := (cumLen_mono e x) (Nat.succ_le_succ (Nat.zero_le ky))
      rw [cumLen_succ, cumLen_zero, zero_add] at h
      exact h
    exact he (by omega)
  intro x y heq
  suffices h : ∀ (n : ℕ) (x y : ℕ → S), unaryEncode e x = unaryEncode e y → x n = y n from
    funext fun n ↦ h n x y heq
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
    intro x y heq
    have h0 : x 0 = y 0 := hx0 x y heq
    have hcl1 : cumLen e x 1 = cumLen e y 1 := by simp [cumLen_succ, cumLen_zero, h0]
    have hsh : unaryEncode e (shift x) = unaryEncode e (shift y) := by
      rw [← Function.iterate_one shift, ← unaryEncode_shift e x 1, ← unaryEncode_shift e y 1,
        hcl1, heq]
    simpa [shift_apply] using ih (shift x) (shift y) hsh

private lemma measurable_unaryEncode {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] (e : S → ℕ) : Measurable (unaryEncode e) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  refine measurable_to_countable' fun b ↦ ?_
  let pad (w : Fin (m + 1) → S) (i : ℕ) : S :=
    if h : i < m + 1 then w ⟨i, h⟩ else w ⟨0, Nat.zero_lt_succ m⟩
  let hasCode (w : Fin (m + 1) → S) : Prop :=
    ∃ k : ℕ, k ≤ m ∧ m + 1 = cumLen e (pad w) (k + 1)
  let decHasCode : DecidablePred hasCode := Classical.decPred _
  have htrue : (fun x : ℕ → S ↦ unaryEncode e x m) ⁻¹' {true} =
      ⋃ w : Fin (m + 1) → S,
        if hasCode w then ⋂ i : Fin (m + 1), {x : ℕ → S | x i.val = w i} else ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (unaryEncode_eq_true_iff e x m).mp hx
      have hkm : k ≤ m := by
        by_contra hgt
        have h1 : m + 1 < k + 1 := by omega
        have h2 := cumLen_ge e x (k + 1)
        omega
      refine ⟨fun i ↦ x i.val, ?_⟩
      have hsum_eq : cumLen e (pad (fun i ↦ x i.val)) (k + 1) = cumLen e x (k + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m + 1 := (Finset.mem_range.mp hi).trans_le (by omega)
        have hpad : pad (fun i ↦ x i.val) i = x i := dite_eq_left hi_lt
        rw [hpad]
      have hcond : hasCode (fun i ↦ x i.val) := ⟨k, hkm, hk.trans hsum_eq.symm⟩
      simp only [ite_eq_left hcond, mem_iInter, mem_ofPred_eq, implies_true]
    · rintro ⟨w, hw⟩
      by_cases hcond : hasCode w
      · rw [ite_eq_left hcond] at hw
        obtain ⟨k, hkm, hk⟩ := hcond
        have hxw : ∀ i : Fin (m + 1), x i.val = w i := by simpa using hw
        rw [unaryEncode_eq_true_iff]
        refine ⟨k, hk.trans (Finset.sum_congr rfl fun i hi ↦ ?_)⟩
        have him : i < m + 1 := (Finset.mem_range.mp hi).trans_le (by omega)
        have hpad : pad w i = x i := (dite_eq_left him).trans (hxw ⟨i, him⟩).symm
        rw [hpad]
      · rw [ite_eq_right hcond] at hw
        exact False.elim hw
  have htrue_meas : MeasurableSet ((fun x : ℕ → S ↦ unaryEncode e x m) ⁻¹' {true}) := by
    rw [htrue]
    refine MeasurableSet.iUnion fun w ↦ ?_
    by_cases hcond : hasCode w
    · rw [ite_eq_left hcond]
      refine MeasurableSet.iInter fun i ↦ ?_
      change MeasurableSet ((fun x : ℕ → S ↦ x i.val) ⁻¹' {w i})
      exact (measurable_pi_apply i.val) (measurableSet_singleton (w i))
    · rw [ite_eq_right hcond]
      exact MeasurableSet.empty
  cases b
  · have hfalse : (fun x : ℕ → S ↦ unaryEncode e x m) ⁻¹' {false} =
        ((fun x : ℕ → S ↦ unaryEncode e x m) ⁻¹' {true})ᶜ := by
      ext x; cases unaryEncode e x m <;> simp
    exact hfalse ▸ htrue_meas.compl
  · exact htrue_meas

/-- **Dougherty–Jackson–Kechris theorem (`[DJK, Corollary 8.2]`)**: for any countable standard Borel
alphabet `S`, shift tail equivalence `PiNat.shiftTailEquivSetoid S` is hyperfinite Borel. -/
theorem isHyperfiniteBorel_shiftTailEquivSetoid {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Countable S] :
    (shiftTailEquivSetoid S).IsHyperfiniteBorel := by
  classical
  let _ : Encodable S := Encodable.ofCountable S
  let f : (ℕ → S) → (ℕ → Bool) := unaryEncode Encodable.encode
  have hf_meas : Measurable f := measurable_unaryEncode Encodable.encode
  have hf_inj : Injective f := unaryEncode_injective Encodable.encode_injective
  have hf_red : ∀ x y : ℕ → S, shiftTailEquivSetoid S x y ↔
      shiftTailEquivSetoid Bool (f x) (f y) := by
    intro x y
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨cumLen Encodable.encode x a, cumLen Encodable.encode y b, ?_⟩
      dsimp [f]
      rw [unaryEncode_shift, unaryEncode_shift, hab]
    · rintro ⟨A, B, hAB⟩
      have hlt : A < cumLen Encodable.encode x (A + 1) := by
        have := cumLen_ge Encodable.encode x (A + 1); omega
      let d := cumLen Encodable.encode x (A + 1) - A
      have hd_pos : 1 ≤ d := by omega
      have htrue_x : (shift^[A] (f x)) (d - 1) = true := by
        rw [shift_iterate_apply, show d - 1 + A = cumLen Encodable.encode x (A + 1) - 1 by omega]
        exact unaryEncode_cumLen_pred Encodable.encode x A
      have htrue_y : (f y) (d - 1 + B) = true := by
        have hy_sh : (f y) (d - 1 + B) = (shift^[B] (f y)) (d - 1) := by
          rw [shift_iterate_apply]
        rw [hy_sh, ← hAB]
        exact htrue_x
      obtain ⟨l, hl⟩ := (unaryEncode_eq_true_iff Encodable.encode y (d - 1 + B)).mp htrue_y
      have hBd : B + d = cumLen Encodable.encode y (l + 1) := by omega
      have hf_eq : f (shift^[A + 1] x) = f (shift^[l + 1] y) := by
        dsimp [f]
        calc unaryEncode Encodable.encode (shift^[A + 1] x)
            = shift^[cumLen Encodable.encode x (A + 1)] (unaryEncode Encodable.encode x) :=
              (unaryEncode_shift Encodable.encode x (A + 1)).symm
          _ = shift^[d + A] (unaryEncode Encodable.encode x) := by
              rw [show cumLen Encodable.encode x (A + 1) = d + A by omega]
          _ = shift^[d] (shift^[A] (f x)) := Function.iterate_add_apply _ _ _ _
          _ = shift^[d] (shift^[B] (f y)) := by rw [hAB]
          _ = shift^[B + d] (unaryEncode Encodable.encode y) := by
              rw [add_comm B d, ← Function.iterate_add_apply]
          _ = shift^[cumLen Encodable.encode y (l + 1)] (unaryEncode Encodable.encode y) := by
              rw [hBd]
          _ = unaryEncode Encodable.encode (shift^[l + 1] y) :=
              unaryEncode_shift Encodable.encode y (l + 1)
      exact ⟨A + 1, l + 1, hf_inj hf_eq⟩
  exact Setoid.IsHyperfiniteBorel.of_injective_borelReduction hf_meas hf_inj hf_red
    isHyperfiniteBorel_shiftTailEquivSetoid_bool

end ShiftTailHyperfiniteness

section Witnesses

/-- Non-vacuity witness: `(ℕ → Fin 2, (PiNat.shiftFunctionalGraph (Fin 2)).pathEDist)` has Borel
asymptotic dimension at most `1`. -/
theorem hasBorelAsymptoticDimLe_one_shift_fin_two :
    HasBorelAsymptoticDimLe (shiftFunctionalGraph (Fin 2)).pathEDist 1 :=
  hasBorelAsymptoticDimLe_one_shiftFunctionalGraph

/-- Sharpness witness: `(ℕ → Fin 2, (PiNat.shiftFunctionalGraph (Fin 2)).pathEDist)` does not
have Borel asymptotic dimension `0`. -/
theorem not_hasBorelAsymptoticDimLe_zero_shift_fin_two :
    ¬ HasBorelAsymptoticDimLe (shiftFunctionalGraph (Fin 2)).pathEDist 0 := by
  intro h0
  have hlf : (shiftFunctionalGraph (Fin 2)).IsLocallyFiniteBorelGraph :=
    isBorelGraph_shiftFunctionalGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree
      hasBoundedDegree_shiftFunctionalGraph
  have hfin := SimpleGraph.HasBorelAsymptoticDimLe.isFiniteBorel_reachableSetoid hlf h0
  let x₀ : ℕ → Fin 2 := fun _ ↦ 0
  let seq : ℕ → (ℕ → Fin 2) := fun k ↦ prependWord (List.replicate k 1) x₀
  have hseq_lt : ∀ {a b : ℕ}, a < b → seq a ≠ seq b := fun {a b} hlt hab ↦ by
    have ha : seq a a = 0 := by
      have hge : (List.replicate a (1 : Fin 2)).length ≤ a := by simp
      simp [seq, prependWord_apply_of_le hge, x₀]
    have hb : seq b a = 1 := by
      have hlen : a < (List.replicate b (1 : Fin 2)).length := by simp [hlt]
      simp [seq, prependWord_apply_of_lt hlen]
    rw [hab] at ha
    exact absurd (ha.symm.trans hb) (by decide)
  have hseq_inj : Injective seq := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hseq_lt h)
    · rfl
    · exact absurd hab.symm (hseq_lt h)
  have hsub : Set.range seq ⊆ {y : ℕ → Fin 2 | (shiftFunctionalGraph (Fin 2)).Reachable x₀ y} := by
    rintro _ ⟨k, rfl⟩
    change (shiftFunctionalGraph (Fin 2)).Reachable x₀ (seq k)
    rw [reachable_shiftFunctionalGraph_iff]
    refine ⟨0, k, ?_⟩
    ext n
    simp [seq, shift_iterate_apply, prependWord_apply_of_le, x₀]
  exact Set.infinite_range_of_injective hseq_inj ((hfin.finite_equivClass x₀).subset hsub)

/-- Collapse witness: for the singleton alphabet `Unit`, the shift graph has Borel asymptotic
dimension `0`. -/
theorem hasBorelAsymptoticDimLe_zero_shift_unit :
    HasBorelAsymptoticDimLe (shiftFunctionalGraph Unit).pathEDist 0 := by
  refine hasBorelAsymptoticDimLe_zero_of_bounded_finiteDistRel
    isCountableBorelExtendedMetric_pathEDist_shiftFunctionalGraph.isBorelExtendedMetric
    (D := 0) (by simp) fun x y _ ↦ ?_
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  exact (shiftFunctionalGraph Unit).pathEDist_self x |>.le

end Witnesses

end PiNat
