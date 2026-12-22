module

public import PaperLib.Dynamics.FixedPoints.DoldCongruence
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

import Mathlib.Data.Finset.NatDivisors
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Arnold–Zarelua Matrix Trace Congruences, $p$-adic Trace Limits, and Teichmüller Sums

This module formalizes the arithmetic congruences satisfied by traces of powers of integer matrices,
their $p$-adic limits, and Zarelua's Teichmüller-lift formula over nonarchimedean local fields
under standard Lean axioms:

1. **Arnold–Zarelua and Gauss–Dold congruences**: cyclic shift orbits on closed walks yield
   $\mathrm{tr}(A^{p^{j+1}}) \equiv \mathrm{tr}(A^{p^j}) \pmod{p^{j+1}}$
   (`Matrix.trace_pow_prime_pow_succ_modEq`),
   $\mathrm{tr}(A^n) \equiv \mathrm{tr}(A^{n/p}) \pmod{p^{v_p(n)}}$
   (`Matrix.trace_pow_div_prime_modEq`), and $n \mid \sum_{d \mid n} \mu(n/d)\,\mathrm{tr}(A^d)$
   (`Matrix.isDoldCongruent_traceSeq`).
2. **$p$-adic trace limits**: $j \mapsto \mathrm{tr}(A^{p^j})$ converges in $\mathbb{Z}_p$ to
   `Matrix.padicTraceLimit p A` (`Matrix.tendsto_trace_pow_prime_pow_padicTraceLimit`) with
   $p^{j+1} \mid (\mathrm{padicTraceLimit}_p(A) - \mathrm{tr}(A^{p^j}))$
   (`Matrix.padicTraceLimit_sub_trace_pow_dvd`).
3. **Zarelua's Teichmüller-lift identity**: in any compatible local field extension
   $K / \mathbb{Q}_p$ over which $\chi_A$ splits, the image of `Matrix.padicTraceLimit p A` lies in
   $\mathcal{O}_K$ and equals $\sum_{\bar\lambda} \omega_K(\bar\lambda)$ over the roots of the
   reduced characteristic polynomial in $\kappa_K$
   (`Matrix.padicTraceLimit_integer_eq_sum_teichmullerLift`,
   `Matrix.algebraMap_padicTraceLimit_eq_sum_teichmullerLift`,
   `Matrix.exists_localField_padicTraceLimit_eq_sum_teichmullerLift`).
4. **Concrete $2 \times 2$ witnesses**: sharpness and the ramified $5$-adic identity
   $(\mathrm{padicTraceLimit}_5(F))^2 = -4$ on $F = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$.

## References

* Yotam Svoray, *The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete
  Hypertori*, arXiv:2608.28332 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Polynomial Filter Topology IsLocalRing ValuativeRel

/-! ### Section 1: Arnold–Zarelua and Gauss–Dold Congruences for Integer Matrices -/

section ArnoldZarelua

private lemma int_pow_prime_pow_succ_modEq {p : ℕ} (hp : p.Prime) (c : ℤ) (m : ℕ) :
    c ^ (p ^ (m + 1)) ≡ c ^ (p ^ m) [ZMOD (p : ℤ) ^ (m + 1)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hfermat : c ≡ c ^ p [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ZMod.pow_card]
  have hsmod : c ^ p ≡ c [SMOD Ideal.span {(p : ℤ)}] := by
    rw [SModEq.sub_mem, Ideal.mem_span_singleton]; exact hfermat.dvd
  have hpow := hsmod.pow_pow_add_one (Ideal.mem_span_singleton_self (p : ℤ)) m
  rw [← pow_mul, ← pow_succ', SModEq.sub_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hpow
  exact (Int.modEq_iff_dvd.mpr hpow).symm

private def finEquivZMod (k : ℕ) [NeZero k] : Fin k ≃ ZMod k where
  toFun t := (t.val : ZMod k)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv t := Fin.ext (ZMod.val_natCast_of_lt t.isLt)
  right_inv a := ZMod.natCast_zmod_val a

private lemma finEquivZMod_finRotate {k : ℕ} [NeZero k] (t : Fin k) :
    finEquivZMod k (finRotate k t) = finEquivZMod k t + 1 := by
  rw [finRotate_apply]
  rcases eq_or_ne k 1 with rfl | hk1
  · exact Subsingleton.elim _ _
  · have : Fact (1 < k) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne k)) hk1.symm⟩
    simp [finEquivZMod, Fin.val_add, ZMod.natCast_mod]

private def walkWeight {ι : Type*} {k : ℕ} [NeZero k] (A : Matrix ι ι ℤ) (w : ZMod k → ι) : ℤ :=
  ∏ t : ZMod k, A (w t) (w (t + 1))

private def shiftWalk {ι : Type*} {k : ℕ} (g : ZMod k) (w : ZMod k → ι) : ZMod k → ι :=
  fun t ↦ w (t + g)

private lemma shiftWalk_zero {ι : Type*} {k : ℕ} (w : ZMod k → ι) : shiftWalk 0 w = w := by
  funext t; simp [shiftWalk]

private lemma shiftWalk_add {ι : Type*} {k : ℕ} (g₁ g₂ : ZMod k) (w : ZMod k → ι) :
    shiftWalk (g₁ + g₂) w = shiftWalk g₁ (shiftWalk g₂ w) := by
  funext t; simp [shiftWalk, add_assoc, add_comm g₁ g₂]

private lemma shiftWalk_nsmul_eq_self {ι : Type*} {k : ℕ} {g : ZMod k} {w : ZMod k → ι}
    (h : shiftWalk g w = w) (m : ℕ) : shiftWalk (m • g) w = w := by
  induction m with
  | zero => simp [shiftWalk_zero]
  | succ m ih => rw [succ_nsmul, shiftWalk_add, h, ih]

private lemma walkWeight_shiftWalk {ι : Type*} {k : ℕ} [NeZero k] (A : Matrix ι ι ℤ)
    (g : ZMod k) (w : ZMod k → ι) : walkWeight A (shiftWalk g w) = walkWeight A w := by
  simp only [walkWeight, shiftWalk]
  refine (Finset.prod_congr rfl fun t _ ↦ ?_).trans
    (Equiv.prod_comp (Equiv.addRight g) fun t ↦ A (w t) (w (t + 1)))
  simp [add_right_comm]

private lemma trace_pow_eq_sum_walkWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {k : ℕ} [NeZero k] :
    (A ^ k).trace = ∑ w : ZMod k → ι, walkWeight A w := by
  rw [A.trace_pow_eq_sum_prod (NeZero.ne k),
    ← Equiv.sum_comp (Equiv.arrowCongr (finEquivZMod k).symm (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Equiv.prod_comp (finEquivZMod k).symm]
  exact Finset.prod_congr rfl fun a _ ↦ by
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply,
      finEquivZMod_finRotate, Equiv.apply_symm_apply]

private def IsPowPeriodic {ι : Type*} {k : ℕ} (p s : ℕ) (w : ZMod (p ^ k) → ι) : Prop :=
  shiftWalk ((p ^ s : ℕ) : ZMod (p ^ k)) w = w

private lemma isPowPeriodic_self {ι : Type*} {k : ℕ} (p : ℕ) (w : ZMod (p ^ k) → ι) :
    IsPowPeriodic p k w := by simp [IsPowPeriodic, shiftWalk_zero]

private lemma isPowPeriodic_mono {ι : Type*} {k : ℕ} {p s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {w : ZMod (p ^ k) → ι} (hw : IsPowPeriodic p s₁ w) : IsPowPeriodic p s₂ w := by
  unfold IsPowPeriodic at hw ⊢
  have hpow : ((p ^ s₂ : ℕ) : ZMod (p ^ k)) = (p ^ (s₂ - s₁)) • ((p ^ s₁ : ℕ) : ZMod (p ^ k)) := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hs]
  rw [hpow]; exact shiftWalk_nsmul_eq_self hw (p ^ (s₂ - s₁))

private lemma exists_isPowPeriodic {ι : Type*} {k : ℕ} (p : ℕ) (w : ZMod (p ^ k) → ι) :
    ∃ s, IsPowPeriodic p s w := ⟨k, isPowPeriodic_self p w⟩

private noncomputable def minPeriodExp {ι : Type*} {k : ℕ} (p : ℕ) (w : ZMod (p ^ k) → ι) : ℕ := by
  classical exact Nat.find (exists_isPowPeriodic p w)

private lemma minPeriodExp_le {ι : Type*} {k : ℕ} (p : ℕ) (w : ZMod (p ^ k) → ι) :
    minPeriodExp p w ≤ k := by
  classical exact Nat.find_min' (exists_isPowPeriodic p w) (isPowPeriodic_self p w)

private lemma isPowPeriodic_minPeriodExp {ι : Type*} {k : ℕ} (p : ℕ) (w : ZMod (p ^ k) → ι) :
    IsPowPeriodic p (minPeriodExp p w) w := by
  classical exact Nat.find_spec (exists_isPowPeriodic p w)

private lemma not_isPowPeriodic_of_lt_minPeriodExp {ι : Type*} {k : ℕ} (p : ℕ)
    (w : ZMod (p ^ k) → ι) {s : ℕ} (hs : s < minPeriodExp p w) : ¬ IsPowPeriodic p s w := by
  classical exact Nat.find_min (exists_isPowPeriodic p w) hs

private lemma isPowPeriodic_shiftWalk_iff {ι : Type*} {k : ℕ} (p s : ℕ) (g : ZMod (p ^ k))
    (w : ZMod (p ^ k) → ι) : IsPowPeriodic p s (shiftWalk g w) ↔ IsPowPeriodic p s w := by
  simp only [IsPowPeriodic]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← shiftWalk_add, add_comm, shiftWalk_add, h]⟩
  have h1 := congrArg (shiftWalk (-g)) h; simp only [← shiftWalk_add] at h1
  rwa [add_left_comm (-g), neg_add_cancel, add_zero, shiftWalk_zero] at h1

private lemma shiftWalk_eq_self_iff_castHom_eq_zero {ι : Type*} {k p : ℕ} (hp : p.Prime)
    (w : ZMod (p ^ k) → ι) (g : ZMod (p ^ k)) :
    shiftWalk g w = w ↔
      ZMod.castHom (pow_dvd_pow p (minPeriodExp_le p w)) (ZMod (p ^ minPeriodExp p w)) g = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set s := minPeriodExp p w
  have hs_le : s ≤ k := minPeriodExp_le p w
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hcast : ZMod.castHom (pow_dvd_pow p hs_le) (ZMod (p ^ s)) g = 0 ↔ p ^ s ∣ g.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val g, map_natCast, ZMod.natCast_eq_zero_iff]
  rw [hcast]
  refine ⟨fun hfix ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · by_contra hndvd
    have hg0 : g.val ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
    set r := padicValNat p g.val; set u := g.val.divMaxPow p
    have hu_eq : u * p ^ r = g.val := Nat.divMaxPow_mul_pow_padicValNat p g.val
    have hup : ¬ p ∣ u := Nat.not_dvd_divMaxPow hp.one_lt hg0
    have hr_lt : r < s := by
      by_contra hge
      exact hndvd ((pow_dvd_pow p (not_lt.mp hge)).trans ⟨u, by rw [← hu_eq, mul_comm]⟩)
    obtain ⟨u₀, hu₀⟩ := (ZMod.isUnit_iff_coprime u (p ^ k)).mpr
      ((hp.coprime_iff_not_dvd.mpr hup).symm.pow_right k)
    set coeff : ZMod (p ^ k) := (↑u₀⁻¹ : ZMod (p ^ k)) * ((p ^ (s - 1 - r) : ℕ) : ZMod (p ^ k))
    have hmul : coeff.val • g = ((p ^ (s - 1) : ℕ) : ZMod (p ^ k)) := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      have hg_eq : g = (u : ZMod (p ^ k)) * ((p ^ r : ℕ) : ZMod (p ^ k)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val g, ← hu_eq, Nat.cast_mul]
      calc coeff * g
        _ = ((↑u₀⁻¹ : ZMod (p ^ k)) * (u : ZMod (p ^ k))) *
            (((p ^ (s - 1 - r) : ℕ) : ZMod (p ^ k)) * ((p ^ r : ℕ) : ZMod (p ^ k))) := by
            rw [hg_eq]; ring
        _ = ((p ^ (s - 1) : ℕ) : ZMod (p ^ k)) := by
            rw [← hu₀, Units.inv_mul, one_mul, ← Nat.cast_mul, ← pow_add,
              Nat.sub_add_cancel (by omega : r ≤ s - 1)]
    exact not_isPowPeriodic_of_lt_minPeriodExp p w (by omega : s - 1 < s)
      (by unfold IsPowPeriodic; rw [← hmul]; exact shiftWalk_nsmul_eq_self hfix coeff.val)
  · have hg : g = m • ((p ^ s : ℕ) : ZMod (p ^ k)) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hm, ZMod.natCast_zmod_val]
    rw [hg]; exact shiftWalk_nsmul_eq_self (isPowPeriodic_minPeriodExp p w) m

private def walkOrbitSetoid (ι : Type*) (k : ℕ) : Setoid (ZMod k → ι) where
  r w₁ w₂ := ∃ g : ZMod k, shiftWalk g w₂ = w₁
  iseqv := {
    refl := fun w ↦ ⟨0, shiftWalk_zero w⟩
    symm := fun ⟨g, hg⟩ ↦ ⟨-g, by rw [← hg, ← shiftWalk_add, neg_add_cancel, shiftWalk_zero]⟩
    trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, by rw [shiftWalk_add, h₂, h₁]⟩
  }

private lemma card_orbit_eq_pow_minPeriodExp {ι : Type*} [Fintype ι] {k p : ℕ} (hp : p.Prime)
    [NeZero (p ^ k)] (w : ZMod (p ^ k) → ι)
    [DecidablePred fun w' : ZMod (p ^ k) → ι ↦ ∃ g : ZMod (p ^ k), shiftWalk g w = w'] :
    (Finset.univ.filter fun w' : ZMod (p ^ k) → ι ↦ ∃ g : ZMod (p ^ k), shiftWalk g w = w').card =
      p ^ minPeriodExp p w := by
  set s := minPeriodExp p w; have hs_le : s ≤ k := minPeriodExp_le p w
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let π := ZMod.castHom (pow_dvd_pow p hs_le) (ZMod (p ^ s))
  rw [← ZMod.card (p ^ s), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun (a : ZMod (p ^ s)) _ ↦ shiftWalk (a.val : ZMod (p ^ k)) w)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val, rfl⟩)
    (fun a₁ _ a₂ _ heq ↦ ?_) (fun w' hw' ↦ ?_)
  · have hfix : shiftWalk ((a₁.val : ZMod (p ^ k)) - (a₂.val : ZMod (p ^ k))) w = w := by
      have h1 := congrArg (shiftWalk (-(a₂.val : ZMod (p ^ k)))) heq
      simp only [← shiftWalk_add] at h1
      rwa [neg_add_cancel, shiftWalk_zero, ← sub_eq_neg_add] at h1
    have hπ := (shiftWalk_eq_self_iff_castHom_eq_zero hp w _).mp hfix
    rwa [map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      sub_eq_zero] at hπ
  · obtain ⟨_, g, rfl⟩ := Finset.mem_filter.mp hw'
    refine ⟨π g, Finset.mem_univ _, ?_⟩
    have hπ : π (((π g).val : ZMod (p ^ k)) - g) = 0 := by
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hfix := (shiftWalk_eq_self_iff_castHom_eq_zero hp w _).mpr hπ
    calc shiftWalk ((π g).val : ZMod (p ^ k)) w
      _ = shiftWalk (g + (((π g).val : ZMod (p ^ k)) - g)) w := by rw [add_sub_cancel]
      _ = shiftWalk g w := by rw [shiftWalk_add, hfix]

private def descendWalk {ι : Type*} {k p s : ℕ} (w : ZMod (p ^ k) → ι) : ZMod (p ^ s) → ι :=
  fun a ↦ w (a.val : ZMod (p ^ k))

private lemma apply_eq_descendWalk_of_isPowPeriodic {ι : Type*} {k p s : ℕ} (hp : p.Prime)
    (hs : s ≤ k) {w : ZMod (p ^ k) → ι} (hw : IsPowPeriodic p s w) (t : ZMod (p ^ k)) :
    w t = descendWalk w (ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ s)) t) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let π := ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ s))
  let a := π t
  have ha : a = (t.val : ZMod (p ^ s)) := by dsimp [a]; rw [← map_natCast π, ZMod.natCast_zmod_val]
  have hdiv : t.val = a.val + p ^ s * (t.val / p ^ s) := by
    rw [ha, ZMod.val_natCast]; exact (Nat.mod_add_div t.val (p ^ s)).symm
  have ht : t = (a.val : ZMod (p ^ k)) + (t.val / p ^ s) • ((p ^ s : ℕ) : ZMod (p ^ k)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t, hdiv]
    rw [nsmul_eq_mul]; push_cast; ring
  simpa only [shiftWalk, descendWalk, ← ht] using
    congrFun (shiftWalk_nsmul_eq_self hw (t.val / p ^ s)) (a.val : ZMod (p ^ k))

private lemma walkWeight_eq_pow_of_isPowPeriodic {ι : Type*} {k p s : ℕ} (hp : p.Prime)
    (hs : s ≤ k) (A : Matrix ι ι ℤ) {w : ZMod (p ^ k) → ι} (hw : IsPowPeriodic p s w) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
    walkWeight A w = (walkWeight A (descendWalk (s := s) w)) ^ (p ^ (k - s)) := by
  intro _ _
  let π := ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ s))
  let u : ZMod (p ^ s) → ι := descendWalk w
  have hw_eq : ∀ t, w t = u (π t) := apply_eq_descendWalk_of_isPowPeriodic hp hs hw
  have hprod : walkWeight A w = ∏ t : ZMod (p ^ k), A (u (π t)) (u (π t + 1)) :=
    Finset.prod_congr rfl fun t _ ↦ by rw [hw_eq t, hw_eq (t + 1), map_add, map_one]
  rw [hprod, ← Finset.prod_fiberwise_of_maps_to (fun t _ ↦ Finset.mem_univ (π t)),
    walkWeight, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hconst_prod : ∏ t ∈ Finset.univ.filter (fun t ↦ π t = a), A (u (π t)) (u (π t + 1)) =
      ∏ _t ∈ Finset.univ.filter (fun t ↦ π t = a), A (u a) (u (a + 1)) :=
    Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  rw [hconst_prod, Finset.prod_const]
  refine congrArg (A (u a) (u (a + 1)) ^ ·) ?_
  rw [← Fintype.card_fin (p ^ (k - s)), ← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun (b : Fin (p ^ (k - s))) _ ↦ ((a.val + b.val * p ^ s : ℕ) : ZMod (p ^ k)))
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
        ZMod.natCast_zmod_val]⟩)
    (fun b₁ _ b₂ _ heq ↦ ?_) (fun t ht ↦ ?_)
  · have hlt (b : Fin (p ^ (k - s))) : a.val + b.val * p ^ s < p ^ k :=
      calc a.val + b.val * p ^ s < (b.val + 1) * p ^ s := by have := ZMod.val_lt a; ring_nf; omega
        _ ≤ p ^ (k - s) * p ^ s := Nat.mul_le_mul_right _ b.isLt
        _ = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hs]
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt b₁), ZMod.val_natCast_of_lt (hlt b₂)] at hval
    exact Fin.ext (Nat.mul_right_cancel (pow_pos hp.pos s) (Nat.add_left_cancel hval))
  · obtain ⟨_, ht⟩ := Finset.mem_filter.mp ht
    have hπt : (t.val : ZMod (p ^ s)) = a := by rw [← map_natCast π, ZMod.natCast_zmod_val, ht]
    have hmod : t.val % p ^ s = a.val := by rw [← hπt, ZMod.val_natCast]
    have hq_lt : t.val / p ^ s < p ^ (k - s) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos s), ← pow_add, Nat.sub_add_cancel hs]
      exact ZMod.val_lt t
    have hdiv : a.val + t.val / p ^ s * p ^ s = t.val := by
      rw [← hmod, mul_comm]; exact Nat.mod_add_div t.val (p ^ s)
    exact ⟨⟨t.val / p ^ s, hq_lt⟩, Finset.mem_univ _, by simp [hdiv]⟩

/-- **Arnold–Zarelua prime-power trace congruence**: for any finite index type `ι`, integer matrix
`A : Matrix ι ι ℤ`, prime `p`, and exponent `j : ℕ`,
$\mathrm{tr}(A^{p^{j+1}}) \equiv \mathrm{tr}(A^{p^j}) \pmod{p^{j+1}}$. -/
theorem trace_pow_prime_pow_succ_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (A ^ (p ^ (j + 1))).trace ≡ (A ^ (p ^ j)).trace [ZMOD (p : ℤ) ^ (j + 1)] := by
  classical
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero (j + 1) hp.ne_zero⟩
  have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  symm
  rw [Int.modEq_iff_dvd, trace_pow_eq_sum_walkWeight A, trace_pow_eq_sum_walkWeight A,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w ↦ IsPowPeriodic p j w)]
  have hnonper : ((p : ℤ) ^ (j + 1)) ∣
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (p ^ (j + 1)) → ι ↦ ¬ IsPowPeriodic p j w),
        walkWeight A w := by
    let S := walkOrbitSetoid ι (p ^ (j + 1))
    rw [← Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (@Quotient.mk _ S w))]
    refine Finset.dvd_sum fun q _ ↦ ?_
    by_cases hne : ((Finset.univ.filter fun w : ZMod (p ^ (j + 1)) → ι ↦
        ¬ IsPowPeriodic p j w).filter fun w ↦ @Quotient.mk _ S w = q) = ∅
    · rw [hne, Finset.sum_empty]; exact dvd_zero _
    · obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
      rcases hw₀ with ⟨hw₀_not, rfl⟩
      have hmin : minPeriodExp p w₀ = j + 1 := by
        have := minPeriodExp_le p w₀; by_contra hne_exp
        exact hw₀_not (isPowPeriodic_mono (by omega) (isPowPeriodic_minPeriodExp p w₀))
      have hfilt : ((Finset.univ.filter fun w : ZMod (p ^ (j + 1)) → ι ↦
          ¬ IsPowPeriodic p j w).filter fun w ↦ @Quotient.mk _ S w = @Quotient.mk _ S w₀) =
          Finset.univ.filter (fun w ↦ ∃ g : ZMod (p ^ (j + 1)), shiftWalk g w₀ = w) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨g, hg⟩ ↦
          ⟨by rw [← hg, isPowPeriodic_shiftWalk_iff]; exact hw₀_not, g, hg⟩⟩
      have hconst : ∑ w ∈ ((Finset.univ.filter fun w : ZMod (p ^ (j + 1)) → ι ↦
          ¬ IsPowPeriodic p j w).filter fun w ↦ @Quotient.mk _ S w = @Quotient.mk _ S w₀),
          walkWeight A w =
          (((Finset.univ.filter fun w : ZMod (p ^ (j + 1)) → ι ↦
            ∃ g, shiftWalk g w₀ = w).card : ℕ) : ℤ) * walkWeight A w₀ := by
        rw [hfilt, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        obtain ⟨_, g, rfl⟩ := Finset.mem_filter.mp hw; exact walkWeight_shiftWalk A g w₀
      rw [hconst, card_orbit_eq_pow_minPeriodExp hp w₀, hmin, Nat.cast_pow]
      exact dvd_mul_right _ _
  let π_j := ZMod.castHom (pow_dvd_pow p j.le_succ) (ZMod (p ^ j))
  have hper_eq : ∑ w ∈ Finset.univ.filter (fun w : ZMod (p ^ (j + 1)) → ι ↦ IsPowPeriodic p j w),
      walkWeight A w = ∑ w₀ : ZMod (p ^ j) → ι, (walkWeight A w₀) ^ p := by
    symm
    refine Finset.sum_bij (fun (w₀ : ZMod (p ^ j) → ι) _ ↦ fun t ↦ w₀ (π_j t))
      (fun w₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        funext fun t ↦ congrArg w₀ (by rw [map_add, map_natCast, ZMod.natCast_self, add_zero])⟩)
      (fun w₁ _ w₂ _ heq ↦ funext fun a ↦ by
        simpa [π_j, ZMod.natCast_zmod_val] using congrFun heq (a.val : ZMod (p ^ (j + 1))))
      (fun w hw ↦ ⟨descendWalk w, Finset.mem_univ _, funext fun t ↦
        (apply_eq_descendWalk_of_isPowPeriodic hp j.le_succ (Finset.mem_filter.mp hw).2 t).symm⟩)
      (fun w₀ _ ↦ ?_)
    have hper : IsPowPeriodic p j (fun t ↦ w₀ (π_j t)) :=
      funext fun t ↦ congrArg w₀ (by rw [map_add, map_natCast, ZMod.natCast_self, add_zero])
    have hdesc : descendWalk (s := j) (fun t ↦ w₀ (π_j t)) = w₀ := by
      funext a; simp [descendWalk, π_j]
    have hwt := walkWeight_eq_pow_of_isPowPeriodic hp j.le_succ A hper
    simpa [hdesc] using hwt.symm
  rw [hper_eq, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine dvd_add ?_ hnonper
  let S₀ := walkOrbitSetoid ι (p ^ j)
  rw [← Finset.sum_fiberwise_of_maps_to (fun w₀ _ ↦ Finset.mem_univ (@Quotient.mk _ S₀ w₀))]
  refine Finset.dvd_sum fun q _ ↦ ?_
  by_cases hne : (Finset.univ.filter fun w₀ : ZMod (p ^ j) → ι ↦ @Quotient.mk _ S₀ w₀ = q) = ∅
  · rw [hne, Finset.sum_empty]; exact dvd_zero _
  · obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hw₀
    set s := minPeriodExp p w₀; have hs_le : s ≤ j := minPeriodExp_le p w₀
    have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
    set c : ℤ := walkWeight A (descendWalk (s := s) w₀)
    have hfilt : (Finset.univ.filter fun w' : ZMod (p ^ j) → ι ↦
        @Quotient.mk _ S₀ w' = @Quotient.mk _ S₀ w₀) =
        Finset.univ.filter (fun w' ↦ ∃ g : ZMod (p ^ j), shiftWalk g w₀ = w') := by
      ext w'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]; rfl
    have hw₀_wt : walkWeight A w₀ = c ^ (p ^ (j - s)) :=
      walkWeight_eq_pow_of_isPowPeriodic hp hs_le A (isPowPeriodic_minPeriodExp p w₀)
    have horbit : ∑ w' ∈ Finset.univ.filter (fun w' : ZMod (p ^ j) → ι ↦
        @Quotient.mk _ S₀ w' = @Quotient.mk _ S₀ w₀),
        (walkWeight A w' ^ p - walkWeight A w') =
        ((p : ℤ) ^ s) * (c ^ (p ^ (j - s + 1)) - c ^ (p ^ (j - s))) := by
      rw [hfilt]
      have hconst : ∑ w' ∈ Finset.univ.filter (fun w' ↦ ∃ g : ZMod (p ^ j), shiftWalk g w₀ = w'),
          (walkWeight A w' ^ p - walkWeight A w') =
          (((Finset.univ.filter fun w' : ZMod (p ^ j) → ι ↦
            ∃ g, shiftWalk g w₀ = w').card : ℕ) : ℤ) * (walkWeight A w₀ ^ p - walkWeight A w₀) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun w' hw' ↦ ?_
        obtain ⟨_, g, rfl⟩ := Finset.mem_filter.mp hw'; rw [walkWeight_shiftWalk]
      rw [hconst, card_orbit_eq_pow_minPeriodExp hp w₀, Nat.cast_pow, hw₀_wt, ← pow_mul, ← pow_succ]
    rw [horbit, show j + 1 = s + (j - s + 1) by omega, pow_add]
    exact mul_dvd_mul_left ((p : ℤ) ^ s) (int_pow_prime_pow_succ_modEq hp c (j - s)).symm.dvd

/-- **General prime-divisor trace congruence**: for any integer matrix `A : Matrix ι ι ℤ`, prime
`p` dividing `n > 0`, $\mathrm{tr}(A^n) \equiv \mathrm{tr}(A^{n/p}) \pmod{p^{v_p(n)}}$. -/
theorem trace_pow_div_prime_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn : 0 < n) :
    (A ^ n).trace ≡ (A ^ (n / p)).trace [ZMOD (p : ℤ) ^ padicValNat p n] := by
  set r := padicValNat p n; set m := n.divMaxPow p
  have hr_pos : 1 ≤ r := by
    dsimp [r]; rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne', pow_one]
    exact hdvd
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr_pos
  have hn_eq : n = m * p ^ ((r - 1) + 1) := by
    rw [hr_eq]; exact (Nat.divMaxPow_mul_pow_padicValNat p n).symm
  have hdiv_eq : n / p = m * p ^ (r - 1) := by
    rw [hn_eq, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
  have hstep := trace_pow_prime_pow_succ_modEq (A ^ m) hp (r - 1)
  rwa [← pow_mul, ← pow_mul, ← hn_eq, ← hdiv_eq, hr_eq] at hstep

/-- Integer matrix power-trace sequence $n \mapsto \mathrm{tr}(A^n)$ for $n \ge 1$, normalized to
$0$ at $n = 0$. -/
@[expose]
def traceSeq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else (A ^ n).trace

/-- Definitional equality for `Matrix.traceSeq`. -/
theorem traceSeq_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    A.traceSeq = fun n ↦ if n = 0 then 0 else (A ^ n).trace := rfl

/-- Pointwise evaluation of `Matrix.traceSeq`. -/
@[grind =]
theorem traceSeq_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (n : ℕ) :
    A.traceSeq n = if n = 0 then 0 else (A ^ n).trace := rfl

/-- Evaluation of `Matrix.traceSeq` at $0$. -/
@[simp, grind =]
theorem traceSeq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    A.traceSeq 0 = 0 := rfl

/-- Evaluation of `Matrix.traceSeq` at a nonzero exponent $n$. -/
@[simp, grind =]
theorem traceSeq_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    {n : ℕ} (hn : n ≠ 0) : A.traceSeq n = (A ^ n).trace := by simp [traceSeq_apply, hn]

/-- Evaluation of `Matrix.traceSeq` at $1$ recovers `A.trace`. -/
theorem traceSeq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    A.traceSeq 1 = A.trace := by simp

private lemma pow_padicValNat_dvd_moebiusDivisorSum_traceSeq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) {n p : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ((p : ℤ) ^ padicValNat p n) ∣ Dynamics.moebiusDivisorSum A.traceSeq n := by
  by_cases hdvd : p ∣ n
  · set r := padicValNat p n; set m := n.divMaxPow p
    have hr_pos : 1 ≤ r := by
      dsimp [r]
      rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne', pow_one]
      exact hdvd
    have hm : p ^ r * m = n := by rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat p n
    have hpm : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.one_lt hn.ne'
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by simp [← hm, h0])
    have hcop : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left r
    rw [Dynamics.moebiusDivisorSum_eq_sum_divisors]
    open scoped Pointwise in
    have hdiv_sum : ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * A.traceSeq d =
        ∑ a ∈ Finset.range (r + 1), ∑ e ∈ m.divisors,
          ArithmeticFunction.moebius (p ^ (r - a) * (m / e)) * A.traceSeq (p ^ a * e) := by
      rw [← hm, Nat.divisors_mul, Finset.mul_def,
        Finset.sum_image (Nat.Coprime.mul_injOn_divisors hcop), Finset.sum_product,
        Nat.divisors_prime_pow hp, Finset.sum_map]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun e he ↦ ?_
      simp only [Function.Embedding.coeFn_mk]
      have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Nat.mul_div_mul_comm (pow_dvd_pow p ha_le) (Nat.mem_divisors.mp he).1,
        Nat.pow_div ha_le hp.pos]
    rw [hdiv_sum, show r + 1 = (r - 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlow_zero : ∑ a ∈ Finset.range (r - 1), ∑ e ∈ m.divisors,
        ArithmeticFunction.moebius (p ^ (r - a) * (m / e)) * A.traceSeq (p ^ a * e) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      have ha_lt : a < r - 1 := Finset.mem_range.mp ha
      have hnsq : ¬ Squarefree (p ^ (r - a) * (m / e)) := fun hsq ↦
        hp.not_isUnit ((hsq.squarefree_of_dvd (dvd_mul_right _ _)) p
          (by simpa [sq] using pow_dvd_pow p (by omega : 2 ≤ r - a)))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
    have hexp_r : (r - 1) + 1 = r := by omega
    rw [hlow_zero, zero_add, show r - (r - 1) = 1 by omega,
      show r - ((r - 1) + 1) = 0 by omega, hexp_r, pow_one, pow_zero, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun e he ↦ ?_
    have he_dvd : e ∣ m := (Nat.mem_divisors.mp he).1
    have hcop_me : Nat.Coprime p (m / e) :=
      hp.coprime_iff_not_dvd.mpr fun hp_me ↦ hpm (hp_me.trans (Nat.div_dvd_of_dvd he_dvd))
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hm_pos
    rw [one_mul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_me,
      ArithmeticFunction.moebius_apply_prime hp,
      A.traceSeq_of_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) he_pos.ne'),
      A.traceSeq_of_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) he_pos.ne'),
      show -1 * ArithmeticFunction.moebius (m / e) * (A ^ (p ^ (r - 1) * e)).trace +
        ArithmeticFunction.moebius (m / e) * (A ^ (p ^ r * e)).trace =
        ArithmeticFunction.moebius (m / e) *
          ((A ^ (p ^ r * e)).trace - (A ^ (p ^ (r - 1) * e)).trace) by ring]
    have hcong := trace_pow_prime_pow_succ_modEq (A ^ e) hp (r - 1)
    rw [← pow_mul, ← pow_mul, mul_comm e, mul_comm e, hexp_r] at hcong
    exact dvd_mul_of_dvd_right hcong.symm.dvd _
  · have hval : padicValNat p n = 0 := by
      rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hdvd
    rw [hval, pow_zero]; exact one_dvd _

private lemma nat_dvd_of_forall_prime_pow_padicValNat_dvd {n M : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ^ padicValNat p n ∣ M) : n ∣ M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact one_dvd M
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      set p := n.minFac; set r := padicValNat p n; set m := n.divMaxPow p
      have hm_eq : p ^ r * m = n := by rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat p n
      have hpm : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.one_lt hn.ne'
      have hr_pos : 1 ≤ r := by
        dsimp [r]
        rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne', pow_one]
        exact Nat.minFac_dvd n
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by simp [← hm_eq, h0])
      have hm_lt : m < n := by have := Nat.one_lt_pow (by omega : r ≠ 0) hp.one_lt; nlinarith
      have hm_dvd : m ∣ M := ih m hm_lt hm_pos fun q hq ↦ by
        by_cases hqp : q = p
        · rw [hqp, show padicValNat p m = 0 by
            rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hpm, pow_zero]
          exact one_dvd M
        · have hle : padicValNat q m ≤ padicValNat q n := by
            conv_rhs => rw [Nat.padicValNat_def]
            rw [← Nat.pow_dvd_iff_le_multiplicity hq.ne_one hn.ne', ← hm_eq]
            exact dvd_mul_of_dvd_right
              ⟨m.divMaxPow q, by rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat q m).symm⟩
              (p ^ r)
          exact (pow_dvd_pow q hle).trans (h q hq)
      rw [← hm_eq]
      exact ((hp.coprime_iff_not_dvd.mpr hpm).pow_left r).mul_dvd_of_dvd_of_dvd (h p hp) hm_dvd

/-- **Gauss–Dold congruence theorem for integer matrices**: for any integer matrix
`A : Matrix ι ι ℤ`, the power-trace sequence $n \mapsto \mathrm{tr}(A^n)$ satisfies Dold's
congruences $n \mid \sum_{d \mid n} \mu(n/d)\,\mathrm{tr}(A^d)$ for all $n \ge 1$. -/
theorem isDoldCongruent_traceSeq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Dynamics.IsDoldCongruent A.traceSeq := by
  rw [Dynamics.isDoldCongruent_iff]; intro n hn
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  refine nat_dvd_of_forall_prime_pow_padicValNat_dvd hn fun p hp ↦ ?_
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Int.dvd_natAbs]
  exact pow_padicValNat_dvd_moebiusDivisorSum_traceSeq A hp hn

end ArnoldZarelua

/-! ### Section 2: $p$-adic Trace Limit -/

section PadicTraceLimit

/-- The **$p$-adic trace limit** $\lim_{j \to \infty} \mathrm{tr}(A^{p^j}) \in \mathbb{Z}_p$ of an
integer matrix `A : Matrix ι ι ℤ` for a prime `p`. -/
noncomputable def padicTraceLimit (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun j ↦ (A ^ (p ^ j)).trace)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun j ↦ (A ^ (p ^ j)).trace) p fun j ↦
      (pow_dvd_pow (p : ℤ) j.le_succ).trans
        (A.trace_pow_prime_pow_succ_modEq Fact.out j).symm.dvd)

/-- Truncating `A.padicTraceLimit p` modulo $p^j$ recovers $\mathrm{tr}(A^{p^j}) \bmod p^j$. -/
@[simp, grind =]
theorem toZModPow_padicTraceLimit (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (j : ℕ) :
    PadicInt.toZModPow j (A.padicTraceLimit p) = ((A ^ (p ^ j)).trace : ZMod (p ^ j)) :=
  PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i ↦ (A ^ (p ^ i)).trace) p
    (fun i ↦ (pow_dvd_pow (p : ℤ) i.le_succ).trans
      (A.trace_pow_prime_pow_succ_modEq Fact.out i).symm.dvd) j

/-- Truncating `A.padicTraceLimit p` modulo $p^{j+1}$ already agrees with
$\mathrm{tr}(A^{p^j}) \bmod p^{j+1}$. -/
theorem toZModPow_succ_padicTraceLimit (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) (j : ℕ) :
    PadicInt.toZModPow (j + 1) (A.padicTraceLimit p) =
      ((A ^ (p ^ j)).trace : ZMod (p ^ (j + 1))) := by
  rw [toZModPow_padicTraceLimit, ZMod.intCast_eq_intCast_iff]
  exact A.trace_pow_prime_pow_succ_modEq Fact.out j

/-- Sharp $p$-adic rate of convergence: for every $j \in \mathbb{N}$,
$p^{j+1} \mid (\mathrm{padicTraceLimit}_p(A) - \mathrm{tr}(A^{p^j}))$ in $\mathbb{Z}_p$. -/
theorem padicTraceLimit_sub_trace_pow_dvd (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) (j : ℕ) :
    ((p : ℤ_[p]) ^ (j + 1)) ∣ (A.padicTraceLimit p - ((A ^ (p ^ j)).trace : ℤ_[p])) := by
  rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_intCast, toZModPow_succ_padicTraceLimit]

/-- Weakened $p^j$-divisibility form of `Matrix.padicTraceLimit_sub_trace_pow_dvd`. -/
theorem padicTraceLimit_sub_trace_pow_dvd_pow (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) (j : ℕ) :
    ((p : ℤ_[p]) ^ j) ∣ (A.padicTraceLimit p - ((A ^ (p ^ j)).trace : ℤ_[p])) :=
  (pow_dvd_pow (p : ℤ_[p]) j.le_succ).trans (A.padicTraceLimit_sub_trace_pow_dvd p j)

/-- The sequence $j \mapsto \mathrm{tr}(A^{p^j})$ converges in $\mathbb{Z}_p$ to
`A.padicTraceLimit p`. -/
theorem tendsto_trace_pow_prime_pow_padicTraceLimit (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Tendsto (fun j : ℕ ↦ ((A ^ (p ^ j)).trace : ℤ_[p])) atTop (𝓝 (A.padicTraceLimit p)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨k, fun j hj ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hdvd : (p : ℤ_[p]) ^ k ∣ A.padicTraceLimit p - ((A ^ (p ^ j)).trace : ℤ_[p]) :=
    (pow_dvd_pow (p : ℤ_[p]) hj).trans (A.padicTraceLimit_sub_trace_pow_dvd_pow p j)
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr
    (Ideal.mem_span_singleton.mpr hdvd)).trans_lt hk

/-- Uniqueness of `Matrix.padicTraceLimit`: any limit in $\mathbb{Z}_p$ of
$j \mapsto \mathrm{tr}(A^{p^j})$ equals `A.padicTraceLimit p`. -/
theorem eq_padicTraceLimit_of_tendsto (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) {z : ℤ_[p]}
    (hz : Tendsto (fun j : ℕ ↦ ((A ^ (p ^ j)).trace : ℤ_[p])) atTop (𝓝 z)) :
    z = A.padicTraceLimit p :=
  tendsto_nhds_unique hz (A.tendsto_trace_pow_prime_pow_padicTraceLimit p)

/-- The $p$-adic trace limit of the zero matrix is $0$. -/
@[simp]
theorem padicTraceLimit_zero (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (0 : Matrix ι ι ℤ).padicTraceLimit p = 0 := by
  symm; refine eq_padicTraceLimit_of_tendsto p 0 ?_
  have hconst : (fun j : ℕ ↦ (((0 : Matrix ι ι ℤ) ^ (p ^ j)).trace : ℤ_[p])) = fun _ ↦ 0 := by
    funext j; rw [zero_pow (pow_ne_zero j (Fact.out : p.Prime).ne_zero), trace_zero, Int.cast_zero]
  rw [hconst]; exact tendsto_const_nhds

/-- The $p$-adic trace limit of the identity matrix on `ι` is `Fintype.card ι`. -/
@[simp]
theorem padicTraceLimit_one (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℤ).padicTraceLimit p = (Fintype.card ι : ℤ_[p]) := by
  symm; refine eq_padicTraceLimit_of_tendsto p 1 ?_
  have hconst : (fun j : ℕ ↦ (((1 : Matrix ι ι ℤ) ^ (p ^ j)).trace : ℤ_[p])) =
      fun _ ↦ (Fintype.card ι : ℤ_[p]) := by funext j; simp
  rw [hconst]; exact tendsto_const_nhds

end PadicTraceLimit

/-! ### Section 3: Zarelua's Teichmüller-Lift Identity -/

section TeichmullerIdentity

/-- In any compatible valued extension $K / \mathbb{Q}_p$, the image of `A.padicTraceLimit p` under
`algebraMap ℚ_[p] K` lies in the valuation ring $\mathcal{O}_K$. -/
theorem algebraMap_padicTraceLimit_mem_integer (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    algebraMap ℚ_[p] K (A.padicTraceLimit p : ℚ_[p]) ∈ 𝒪[K] := by
  let z₀ : 𝒪[ℚ_[p]] := (_root_.Padic.integerRingEquiv p).symm (A.padicTraceLimit p)
  have hcoe : (z₀ : ℚ_[p]) = (A.padicTraceLimit p : ℚ_[p]) :=
    _root_.Padic.coe_integerRingEquiv_symm_apply p (A.padicTraceLimit p)
  rw [← hcoe, ← Valuation.HasExtension.coe_algebraMap_valuationSubring_eq
    (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K) z₀]
  exact (algebraMap 𝒪[ℚ_[p]] 𝒪[K] z₀).property

private lemma multiset_roots_frobenius_pow_eq {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (f : ℤ[X]) (hf : (f.map (Int.castRingHom k)).Splits) (j : ℕ) :
    ((f.map (Int.castRingHom k)).roots).map (· ^ (p ^ j)) =
      (f.map (Int.castRingHom k)).roots := by
  set fk : k[X] := f.map (Int.castRingHom k)
  have hmap : fk.map (iterateFrobenius k p j) = fk := by
    dsimp [fk]; rw [Polynomial.map_map]; exact congrArg f.map (RingHom.ext_int _ _)
  calc fk.roots.map (· ^ (p ^ j))
    _ = fk.roots.map (iterateFrobenius k p j) :=
        Multiset.map_congr rfl fun a _ ↦ (iterateFrobenius_def p j a).symm
    _ = (fk.map (iterateFrobenius k p j)).roots := (hf.roots_map (iterateFrobenius k p j)).symm
    _ = fk.roots := by rw [hmap]

private lemma sModEq_multiset_sum {R : Type*} [CommRing R] {I : Ideal R} {α : Type*}
    (s : Multiset α) {f g : α → R} (h : ∀ a ∈ s, f a ≡ g a [SMOD I]) :
    (s.map f).sum ≡ (s.map g).sum [SMOD I] := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- Quantitative congruence form of Zarelua's Teichmüller-lift identity: in a compatible
nonarchimedean local field extension $K / \mathbb{Q}_p$ over which $\chi_A$ splits, for every
$j \in \mathbb{N}$ the trace $\mathrm{tr}(A^{p^j})$ in $\mathcal{O}_K$ is congruent modulo
$\mathfrak{m}_K^{j+1}$ to the sum of the Teichmüller lifts of the residue roots of $\chi_A$. -/
theorem trace_pow_prime_pow_sModEq_sum_teichmullerLift (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hsplit : (A.charpoly.map (Int.castRingHom K)).Splits) (j : ℕ) :
    (((A ^ (p ^ j)).trace : ℤ) : 𝒪[K]) ≡
      (((A.charpoly.map (Int.castRingHom 𝓀[K])).roots).map (TauCeti.teichmullerLift K)).sum
      [SMOD 𝓂[K] ^ (j + 1)] := by
  have : Module.Finite ℚ_[p] K := TauCeti.finite_of_valuativeExtension ℚ_[p] K
  have : CharP 𝓀[K] p := TauCeti.charP_residueField K p
  have hp_mem : (p : 𝒪[K]) ∈ 𝓂[K] := TauCeti.residuePrime_mem_maximalIdeal K p
  set fO : 𝒪[K][X] := A.charpoly.map (Int.castRingHom 𝒪[K])
  set fK : K[X] := A.charpoly.map (Int.castRingHom K)
  set fk : 𝓀[K][X] := A.charpoly.map (Int.castRingHom 𝓀[K])
  have hfO_monic : fO.Monic := A.charpoly_monic.map (Int.castRingHom 𝒪[K])
  have hfK_monic : fK.Monic := A.charpoly_monic.map (Int.castRingHom K)
  have hfO_map_K : fO.map (algebraMap 𝒪[K] K) = fK := by
    dsimp [fO, fK]; rw [Polynomial.map_map]; exact congrArg A.charpoly.map (RingHom.ext_int _ _)
  have hmem_int : ∀ r ∈ fK.roots, r ∈ 𝒪[K] := fun r hr ↦ by
    have hroot : IsRoot (fO.map (algebraMap 𝒪[K] K)) r := by
      rw [hfO_map_K]; exact isRoot_of_mem_roots hr
    exact (Valuation.mem_integer_iff _ _).mpr
      ((Valuation.integer.integers (valuation K)).isIntegral_iff_v_le_one.mp
        ⟨fO, hfO_monic, by rwa [eval₂_eq_eval_map]⟩)
  let RO : Multiset 𝒪[K] := fK.roots.pmap (fun r hr ↦ (⟨r, hr⟩ : 𝒪[K])) hmem_int
  have hRO_map_K : RO.map (algebraMap 𝒪[K] K) = fK.roots := by
    dsimp [RO]; rw [Multiset.map_pmap]
    change Multiset.pmap (fun a _ ↦ a) fK.roots hmem_int = fK.roots
    simp [Multiset.pmap_eq_map]
  have hfO_prod : fO = (RO.map fun x ↦ X - C x).prod := by
    apply Polynomial.map_injective (algebraMap 𝒪[K] K) Subtype.val_injective
    rw [hfO_map_K, hsplit.eq_prod_roots_of_monic hfK_monic, Polynomial.map_multiset_prod,
      Multiset.map_map, ← hRO_map_K, Multiset.map_map]; simp
  have hfk_eq : fk = ((RO.map (residue 𝒪[K])).map fun a ↦ X - C a).prod := by
    have hmap : fO.map (residue 𝒪[K]) = fk := by
      dsimp [fO, fk]; rw [Polynomial.map_map]; exact congrArg A.charpoly.map (RingHom.ext_int _ _)
    rw [← hmap, hfO_prod, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]; simp
  have hfk_splits : fk.Splits := by
    rw [hfk_eq]; refine Splits.multisetProd fun q hq ↦ ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hq; exact Splits.X_sub_C a
  have hfk_roots : fk.roots = RO.map (residue 𝒪[K]) := by
    rw [hfk_eq, roots_multiset_prod_X_sub_C]
  have htrace_O : (((A ^ (p ^ j)).trace : ℤ) : 𝒪[K]) = (RO.map (· ^ (p ^ j))).sum := by
    apply Subtype.val_injective
    have hAK_char : (A.map (Int.castRingHom K)).charpoly = fK := Matrix.charpoly_map A _
    have htrace_K := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (hAK_char ▸ hsplit) (X ^ (p ^ j))
    simp only [map_pow, aeval_X, eval_pow, eval_X, hAK_char] at htrace_K
    have hcast_lhs : (((((A ^ (p ^ j)).trace : ℤ) : 𝒪[K]) : K)) =
        ((A.map (Int.castRingHom K)) ^ (p ^ j)).trace := by
      change algebraMap 𝒪[K] K ((A ^ (p ^ j)).trace : 𝒪[K]) = _
      rw [map_intCast, ← eq_intCast (Int.castRingHom K),
        AddMonoidHom.map_trace (Int.castRingHom K), ← RingHom.mapMatrix_apply, map_pow,
        RingHom.mapMatrix_apply]
    have hcast_rhs : (((RO.map (· ^ (p ^ j))).sum : 𝒪[K]) : K) =
        (fK.roots.map (· ^ (p ^ j))).sum := by
      change algebraMap 𝒪[K] K (RO.map (· ^ (p ^ j))).sum = _
      rw [map_multiset_sum, Multiset.map_map, ← hRO_map_K, Multiset.map_map]; simp
    rw [hcast_lhs, hcast_rhs, htrace_K]
  rw [htrace_O]
  have hterm : (RO.map (· ^ (p ^ j))).sum ≡
      (RO.map fun x ↦ (TauCeti.teichmullerLift K (residue 𝒪[K] x)) ^ (p ^ j)).sum
      [SMOD 𝓂[K] ^ (j + 1)] := by
    refine sModEq_multiset_sum RO fun x _ ↦ ?_
    have hres : x ≡ TauCeti.teichmullerLift K (residue 𝒪[K] x) [SMOD 𝓂[K]] := by
      rw [SModEq.sub_mem, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact (TauCeti.residue_teichmullerLift K (residue 𝒪[K] x)).symm
    exact hres.pow_pow_add_one hp_mem j
  have hrhs_eq : (RO.map fun x ↦ (TauCeti.teichmullerLift K (residue 𝒪[K] x)) ^ (p ^ j)).sum =
      (fk.roots.map (TauCeti.teichmullerLift K)).sum := by
    have hmap_eq : (RO.map fun x ↦ (TauCeti.teichmullerLift K (residue 𝒪[K] x)) ^ (p ^ j)) =
        ((fk.roots.map (· ^ (p ^ j))).map (TauCeti.teichmullerLift K)) := by
      rw [hfk_roots, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ ↦ by simp [Function.comp_apply, map_pow]
    rw [hmap_eq, multiset_roots_frobenius_pow_eq p A.charpoly hfk_splits j]
  rwa [hrhs_eq] at hterm

/-- **Zarelua's Teichmüller-lift identity in $\mathcal{O}_K$**: in any compatible nonarchimedean
local field extension $K / \mathbb{Q}_p$ over which the characteristic polynomial of `A` splits,
the image of `A.padicTraceLimit p` in $\mathcal{O}_K$ equals the sum of the Teichmüller lifts of
the roots of the reduced characteristic polynomial over $\kappa_K$. -/
theorem padicTraceLimit_integer_eq_sum_teichmullerLift (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hsplit : (A.charpoly.map (Int.castRingHom K)).Splits) :
    (⟨algebraMap ℚ_[p] K (A.padicTraceLimit p : ℚ_[p]),
        A.algebraMap_padicTraceLimit_mem_integer p⟩ : 𝒪[K]) =
      (((A.charpoly.map (Int.castRingHom 𝓀[K])).roots).map (TauCeti.teichmullerLift K)).sum := by
  have : Module.Finite ℚ_[p] K := TauCeti.finite_of_valuativeExtension ℚ_[p] K
  have hp_mem : (p : 𝒪[K]) ∈ 𝓂[K] := TauCeti.residuePrime_mem_maximalIdeal K p
  have : IsHausdorff 𝓂[K] 𝒪[K] :=
    IsHausdorff.of_isDomain 𝓂[K] (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top
  let φ : ℤ_[p] →+* 𝒪[K] :=
    (algebraMap 𝒪[ℚ_[p]] 𝒪[K]).comp (_root_.Padic.integerRingEquiv p).symm.toRingHom
  have hφ_eq : φ (A.padicTraceLimit p) =
      ⟨algebraMap ℚ_[p] K (A.padicTraceLimit p : ℚ_[p]),
        A.algebraMap_padicTraceLimit_mem_integer p⟩ := by
    apply Subtype.ext
    exact (Valuation.HasExtension.coe_algebraMap_valuationSubring_eq
      (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K) _).trans
      (congrArg (algebraMap ℚ_[p] K) (_root_.Padic.coe_integerRingEquiv_symm_apply p _))
  rw [← hφ_eq]
  refine (IsHausdorff.eq_iff_smodEq (I := 𝓂[K])).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  rcases n with _ | j
  · simp
  · have hdvd_O : ((p : 𝒪[K]) ^ (j + 1)) ∣
        (φ (A.padicTraceLimit p) - (((A ^ (p ^ j)).trace : ℤ) : 𝒪[K])) := by
      simpa only [map_pow, map_natCast, map_sub, map_intCast] using
        map_dvd φ (A.padicTraceLimit_sub_trace_pow_dvd p j)
    have hsmod₁ : φ (A.padicTraceLimit p) ≡ (((A ^ (p ^ j)).trace : ℤ) : 𝒪[K])
        [SMOD 𝓂[K] ^ (j + 1)] := by
      rw [SModEq.sub_mem]; obtain ⟨q, hq⟩ := hdvd_O; rw [hq]
      exact Ideal.mul_mem_right q (𝓂[K] ^ (j + 1)) (Ideal.pow_mem_pow hp_mem (j + 1))
    exact hsmod₁.trans (A.trace_pow_prime_pow_sModEq_sum_teichmullerLift p hsplit j)

/-- **Zarelua's Teichmüller-lift identity in $K$**: in any compatible nonarchimedean local field
extension $K / \mathbb{Q}_p$ over which the characteristic polynomial of `A` splits, the image of
`A.padicTraceLimit p` in $K$ equals the coerced sum of the Teichmüller lifts of the roots of the
reduced characteristic polynomial over $\kappa_K$. -/
theorem algebraMap_padicTraceLimit_eq_sum_teichmullerLift (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hsplit : (A.charpoly.map (Int.castRingHom K)).Splits) :
    algebraMap ℚ_[p] K (A.padicTraceLimit p : ℚ_[p]) =
      ((((A.charpoly.map (Int.castRingHom 𝓀[K])).roots).map
        (TauCeti.teichmullerLift K)).sum : K) :=
  congrArg Subtype.val (A.padicTraceLimit_integer_eq_sum_teichmullerLift p hsplit)

/-- **Existential splitting-field corollary of Zarelua's Teichmüller-lift identity**: for every
prime `p` and integer matrix `A : Matrix ι ι ℤ`, there exists a finite compatible nonarchimedean
local field extension $K / \mathbb{Q}_p$ (constructed as the splitting field of $\chi_A$ over
$\mathbb{Q}_p$) over which $\chi_A$ splits and `A.padicTraceLimit p` equals the sum of the
Teichmüller lifts of the residue characteristic roots. -/
theorem exists_localField_padicTraceLimit_eq_sum_teichmullerLift (p : ℕ) [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : Algebra ℚ_[p] K) (_ : ValuativeExtension ℚ_[p] K),
      Module.Finite ℚ_[p] K ∧
      (A.charpoly.map (Int.castRingHom K)).Splits ∧
      ∃ hmem : algebraMap ℚ_[p] K (A.padicTraceLimit p : ℚ_[p]) ∈ 𝒪[K],
        (⟨algebraMap ℚ_[p] K (A.padicTraceLimit p : ℚ_[p]), hmem⟩ : 𝒪[K]) =
          (((A.charpoly.map (Int.castRingHom 𝓀[K])).roots).map
            (TauCeti.teichmullerLift K)).sum := by
  let fQp : ℚ_[p][X] := A.charpoly.map (Int.castRingHom ℚ_[p])
  let K : Type := fQp.SplittingField
  have hFin : Module.Finite ℚ_[p] K := inferInstance
  let vRel : ValuativeRel K := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let topK : TopologicalSpace K := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have hLocal : @IsNonarchimedeanLocalField K _ vRel topK :=
    TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have hValExt : @ValuativeExtension ℚ_[p] K _ _ _ vRel _ :=
    TauCeti.algebraicExtension_valuativeExtension ℚ_[p] K
  let _ : ValuativeRel K := vRel; let _ : TopologicalSpace K := topK
  have _ : IsNonarchimedeanLocalField K := hLocal
  have _ : ValuativeExtension ℚ_[p] K := hValExt
  have hsplit : (A.charpoly.map (Int.castRingHom K)).Splits := by
    have hmap : fQp.map (algebraMap ℚ_[p] K) = A.charpoly.map (Int.castRingHom K) := by
      dsimp [fQp]; rw [Polynomial.map_map]; exact congrArg A.charpoly.map (RingHom.ext_int _ _)
    rw [← hmap]; exact Polynomial.SplittingField.splits fQp
  exact ⟨K, inferInstance, vRel, topK, hLocal, inferInstance, hValExt, hFin, hsplit,
    algebraMap_padicTraceLimit_mem_integer p A,
    padicTraceLimit_integer_eq_sum_teichmullerLift p A hsplit⟩

end TeichmullerIdentity

/-! ### Section 4: Concrete $2 \times 2$ Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev fibMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, 0]]

private lemma fibMat_charpoly : fibMat.charpoly = X ^ 2 - X - 1 := by
  rw [Matrix.charpoly_fin_two]; simp [fibMat]; ring

/-- Concrete Arnold–Zarelua witness on $F = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ at
$p = 2, j = 1$: $\mathrm{tr}(F^4) = 7$, $\mathrm{tr}(F^2) = 3$, and
$\mathrm{tr}(F^4) \equiv \mathrm{tr}(F^2) \pmod{4}$. -/
theorem trace_pow_four_modEq_twoByTwo_witness :
    let F : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, 0]]
    (F ^ 4).trace = 7 ∧ (F ^ 2).trace = 3 ∧ (F ^ 4).trace ≡ (F ^ 2).trace [ZMOD 4] :=
  ⟨by decide, by decide, by simpa using trace_pow_prime_pow_succ_modEq fibMat Nat.prime_two 1⟩

/-- Sharpness of the modulus $p^{j+1}$ in `Matrix.trace_pow_prime_pow_succ_modEq`: for
$F = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ at $p = 2, j = 0$, $\mathrm{tr}(F^2) = 3$ and
$\mathrm{tr}(F) = 1$ are congruent modulo $2^1 = 2$ but NOT modulo $2^2 = 4$. -/
theorem not_trace_pow_two_modEq_four_twoByTwo_witness :
    let F : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, 0]]
    (F ^ 2).trace ≡ F.trace [ZMOD 2] ∧ ¬ ((F ^ 2).trace ≡ F.trace [ZMOD 4]) := by decide

/-- Concrete Gauss–Dold witness on $F = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$: its power
trace sequence satisfies `Dynamics.IsDoldCongruent` with non-zero integer Dold exponents
$a_1 = 1$, $a_2 = 1$, $a_3 = 1$. -/
theorem isDoldCongruent_twoByTwo_witness :
    let F : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, 0]]
    Dynamics.IsDoldCongruent F.traceSeq ∧
      Dynamics.doldExponentInt F.traceSeq 1 = 1 ∧
      Dynamics.doldExponentInt F.traceSeq 2 = 1 ∧
      Dynamics.doldExponentInt F.traceSeq 3 = 1 := by
  have ht1 : fibMat.traceSeq 1 = 1 := by decide
  have ht2 : fibMat.traceSeq 2 = 3 := by decide
  have ht3 : fibMat.traceSeq 3 = 4 := by decide
  refine ⟨isDoldCongruent_traceSeq fibMat, by simp, ?_, ?_⟩
  · rw [Dynamics.doldExponentInt_of_ne_zero _ (by decide),
      Dynamics.moebiusDivisorSum_eq_sum_divisors, show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_pair (by decide), Nat.div_self (by decide), Nat.div_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, ArithmeticFunction.moebius_apply_one,
      ht1, ht2]; norm_num
  · rw [Dynamics.doldExponentInt_of_ne_zero _ (by decide),
      Dynamics.moebiusDivisorSum_eq_sum_divisors, show (3 : ℕ).divisors = {1, 3} by decide,
      Finset.sum_pair (by decide), Nat.div_self (by decide), Nat.div_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three, ArithmeticFunction.moebius_apply_one,
      ht1, ht3]; norm_num

local instance instTraceCongruenceFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete ramified $5$-adic Teichmüller witness on
$F = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$: although every finite iterate trace
$\mathrm{tr}(F^{5^j})$ is a rational integer, its $5$-adic trace limit satisfies
$(\mathrm{padicTraceLimit}_5(F))^2 = -4$ in $\mathbb{Z}_5$ (twice the Teichmüller square root of
$-1$ congruent to $3 \pmod 5$). -/
theorem padicTraceLimit_five_sq_twoByTwo_witness :
    ((Matrix.of ![![(1 : ℤ), 1], ![1, 0]]).padicTraceLimit 5) ^ 2 = -4 := by
  obtain ⟨K, instField, instVal, instTop, hLocal, instAlg, hValExt, hFin, _, hmem, heq⟩ :=
    exists_localField_padicTraceLimit_eq_sum_teichmullerLift 5 fibMat
  let _ : Field K := instField; let _ : ValuativeRel K := instVal
  let _ : TopologicalSpace K := instTop; have _ : IsNonarchimedeanLocalField K := hLocal
  let _ : Algebra ℚ_[5] K := instAlg; have _ : ValuativeExtension ℚ_[5] K := hValExt
  have _ : Module.Finite ℚ_[5] K := hFin
  have : CharP 𝓀[K] 5 := TauCeti.charP_residueField K 5
  have hpoly_Z : fibMat.charpoly = (X - 3) ^ 2 + 5 * (X - 2) := by rw [fibMat_charpoly]; ring
  have h5_zero : (5 : 𝓀[K][X]) = 0 := by
    rw [show (5 : 𝓀[K][X]) = ((5 : ℕ) : 𝓀[K][X]) by norm_num, CharP.cast_eq_zero]
  have hpoly_k : fibMat.charpoly.map (Int.castRingHom 𝓀[K]) = (X - C (3 : 𝓀[K])) ^ 2 := by
    rw [hpoly_Z]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_ofNat]
    rw [h5_zero, zero_mul, add_zero, map_ofNat]
  have hroots_k : (fibMat.charpoly.map (Int.castRingHom 𝓀[K])).roots = {3, 3} := by
    rw [hpoly_k, Polynomial.roots_pow, Polynomial.roots_X_sub_C, two_nsmul]; rfl
  have h3_map : (3 : 𝓀[K]) = algebraMap 𝓀[ℚ_[5]] 𝓀[K] (3 : 𝓀[ℚ_[5]]) :=
    (map_ofNat (algebraMap 𝓀[ℚ_[5]] 𝓀[K]) 3).symm
  have hω_sq : (TauCeti.teichmullerLift ℚ_[5] (3 : 𝓀[ℚ_[5]])) ^ 2 = -1 := by
    have : CharP 𝓀[ℚ_[5]] 5 := TauCeti.charP_residueField ℚ_[5] 5
    have h3_sq : (3 : 𝓀[ℚ_[5]]) ^ 2 = -1 := by
      have h10 : (10 : 𝓀[ℚ_[5]]) = 0 := by
        simpa using (CharP.cast_eq_zero_iff 𝓀[ℚ_[5]] 5 10).mpr (by norm_num)
      linear_combination h10
    rw [← map_pow, h3_sq, TauCeti.teichmullerLift_neg_one]
    rw [_root_.Padic.natCard_residueField 5]; decide
  have hsum_sq : ((((fibMat.charpoly.map (Int.castRingHom 𝓀[K])).roots).map
      (TauCeti.teichmullerLift K)).sum) ^ 2 = (-4 : 𝒪[K]) := by
    rw [hroots_k]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, h3_map, ← TauCeti.algebraMap_teichmullerLift]
    set ω5 := TauCeti.teichmullerLift ℚ_[5] (3 : 𝓀[ℚ_[5]])
    calc (algebraMap 𝒪[ℚ_[5]] 𝒪[K] ω5 + algebraMap 𝒪[ℚ_[5]] 𝒪[K] ω5) ^ 2
      _ = algebraMap 𝒪[ℚ_[5]] 𝒪[K] (4 * ω5 ^ 2) := by rw [← map_add, ← map_pow]; congr 1; ring
      _ = (-4 : 𝒪[K]) := by rw [hω_sq, mul_neg, mul_one, map_neg, map_ofNat]
  have hsq : (⟨algebraMap ℚ_[5] K (fibMat.padicTraceLimit 5 : ℚ_[5]), hmem⟩ : 𝒪[K]) ^ 2 =
      (-4 : 𝒪[K]) := by rw [heq, hsum_sq]
  have hK : algebraMap ℚ_[5] K (((fibMat.padicTraceLimit 5) ^ 2 : ℤ_[5]) : ℚ_[5]) =
      algebraMap ℚ_[5] K ((-4 : ℤ_[5]) : ℚ_[5]) := by
    have hval : (algebraMap ℚ_[5] K (fibMat.padicTraceLimit 5 : ℚ_[5])) ^ 2 = (-4 : K) :=
      congrArg (Subtype.val : 𝒪[K] → K) hsq
    rw [PadicInt.coe_pow, map_pow, hval,
      show ((-4 : ℤ_[5]) : ℚ_[5]) = -4 from rfl, map_neg, map_ofNat]
  exact Subtype.val_injective ((algebraMap ℚ_[5] K).injective hK)

end Witnesses

end Matrix
