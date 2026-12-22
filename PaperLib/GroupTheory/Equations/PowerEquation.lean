module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.FreeGroup.Vaught
public import TauCeti.GroupTheory.LimitGroup.Characterization
public import TauCeti.GroupTheory.MalcevEquation

import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import TauCeti.GroupTheory.FreeGroup.Basis
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Fine–Wilf Word Periodicity, Power Equations, and Vaught's Square Condition

Cancellation between powers of reduced words in free groups is governed by simultaneous periodicity
of finite words over an alphabet. Building on `TauCeti`'s `List.commonPrefixLength`,
`FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength`,
`IsFreeGroup.commute_iff_exists_zpow`, `TauCeti.HeisenbergGroup`, and `Group.IsVaught`, this
module develops:

1. **Word periodicity and the sharp Fine–Wilf theorem**: `List.HasWordPeriod p w` ($w_{i+p} = w_i$
   for $i + p < |w|$), closure under prefixes, suffixes, infixes, reversals, and replications, the
   sharp greatest-common-divisor theorem `List.HasWordPeriod.gcd` at threshold
   $p + q - \gcd(p, q) \le |w|$, the threshold witness $[a, b, a]$ of length
   $2 + 3 - \gcd(2, 3) - 1 = 3$, and word-power prefix commutation.
2. **Two-power commutation and cyclically reduced three-power overlap**: commutation and cyclic
   root extraction for $x^m = y^n$ ($m, n \neq 0$) in any free group, reduced-word normal forms for
   powers of cyclically reduced elements of `FreeGroup α`, Fine–Wilf commutation under prefix
   overlap of $(u^{-1})^m$ and $v^n$, and pairwise commutation for cyclically reduced solutions of
   $x^m y^n z^p = 1$ with $m, n, p \ge 4$.
3. **Lyndon's square theorem and universal transfer**: Vaught's square condition `Group.IsVaught`
   in every free group (`IsFreeGroup.isVaught`, via Nielsen–Schreier rank reduction modulo $2$ and
   $2 \times 2$ determinant parity in `TauCeti.HeisenbergGroup ℤ`), cyclic parameterization of
   $x^2 y^2 z^2 = 1$ and $x^2 y^2 = z^2$, permanence under subgroups, embeddings, isomorphisms,
   products, and residual separation (yielding Vaught's condition for residually free, fully
   residually free, and limit groups), and sharpness witnesses in exponent and `DihedralGroup n`.

## Main declarations

* `List.HasWordPeriod`: word periodicity predicate $w_{i+p} = w_i$ ($i + p < |w|$) on `List α`.
* `List.HasWordPeriod.getElem_eq_getElem_mod`, `List.hasWordPeriod_replicate_flatten`,
  `List.eq_replicate_flatten_take_of_hasWordPeriod`: modular residue indexing and power
  decomposition under divisibility of word length.
* `List.HasWordPeriod.gcd`, `List.HasWordPeriod.getElem_eq_getElem_mod_gcd`: the Fine–Wilf
  periodicity theorem at length threshold $p + q - \gcd(p, q) \le |w|$.
* `List.hasWordPeriod_pair_three_and_not_one_of_ne`,
  `List.exists_hasWordPeriod_two_three_not_one`: sharpness of the Fine–Wilf threshold $p + q - d$.
* `List.replicate_flatten_comm_of_take_eq`,
  `List.replicate_flatten_comm_of_le_commonPrefixLength`: common-root decomposition and free-monoid
  commutation of word powers sharing a prefix of length at least $|u| + |v| - \gcd(|u|, |v|)$.
* `IsFreeGroup.commute_of_zpow_eq_zpow`, `IsFreeGroup.exists_common_zpow_of_zpow_eq_zpow`,
  `IsFreeGroup.commute_of_pow_eq_pow`, `IsFreeGroup.exists_common_zpow_of_pow_eq_pow`: two-power
  commutation and common cyclic root extraction in arbitrary free groups.
* `FreeGroup.toWord_pow_of_isCyclicallyReduced`, `FreeGroup.norm_pow_of_isCyclicallyReduced`,
  `FreeGroup.commute_of_isCyclicallyReduced_of_le_commonPrefixLength`,
  `FreeGroup.commute_of_pow_mul_pow_mul_pow_eq_one_of_isCyclicallyReduced`: cyclically reduced
  power normal form, Fine–Wilf overlap commutation, and high-exponent ($m, n, p \ge 4$) three-power
  commutation in `FreeGroup α`.
* `IsFreeGroup.exists_common_zpow_of_sq_mul_sq_mul_sq_eq_one`,
  `IsFreeGroup.commute_of_sq_mul_sq_eq_sq`: Lyndon's square theorem consequences for free groups.
* `Group.IsVaught.of_injective`, `MulEquiv.isVaught_iff`, `Group.IsVaught.subgroup`,
  `Group.IsVaught.prod`, `Group.IsVaught.pi`, `Group.IsVaught.of_forall_exists_monoidHom`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.isVaught`,
  `TauCeti.LimitGroup.IsLimitGroup.isVaught`: permanence and transfer of Vaught's square condition.
* `FreeGroup.mul_sq_mul_eq_one_and_not_commute_of_ne`, `DihedralGroup.not_isVaught`: exponent-$1$
  and dihedral ($n \ge 3$) sharpness counterexamples.

## References

* Alex Bishop, Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented
  Groups*, arXiv:2002.07356 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

universe u v

/-! ### Word Periodicity and the Sharp Fine–Wilf Theorem -/

namespace List

section WordPeriod

variable {α : Type*}

/-- A natural number `p` is a *word period* of a finite word `w : List α` if `w[i + p] = w[i]`
for every index `i` satisfying `i + p < w.length`. -/
def HasWordPeriod (p : ℕ) (w : List α) : Prop :=
  ∀ i : ℕ, (hi : i + p < w.length) → w[i + p] = w[i]

/-- Definitional expansion of `List.HasWordPeriod`. -/
theorem hasWordPeriod_def (p : ℕ) (w : List α) :
    w.HasWordPeriod p ↔ ∀ i : ℕ, (hi : i + p < w.length) → w[i + p] = w[i] := Iff.rfl

/-- Equivalence characterization of `List.HasWordPeriod`. -/
@[grind =]
theorem hasWordPeriod_iff {p : ℕ} {w : List α} :
    w.HasWordPeriod p ↔ ∀ i : ℕ, (hi : i + p < w.length) → w[i + p] = w[i] := Iff.rfl

/-- Every finite word has period `0`. -/
@[simp]
theorem hasWordPeriod_zero (w : List α) : w.HasWordPeriod 0 := fun _ _ ↦ rfl

/-- The empty word has every natural number `p` as a word period. -/
@[simp]
theorem hasWordPeriod_nil (p : ℕ) : ([] : List α).HasWordPeriod p := fun _ hi ↦ by simp at hi

/-- Every singleton word has every natural number `p` as a word period. -/
@[simp]
theorem hasWordPeriod_singleton (a : α) (p : ℕ) : [a].HasWordPeriod p := by
  intro i hi
  simp only [length_cons, length_nil, zero_add] at hi
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ p = 0 := by omega
  rfl

/-- Every natural number `p ≥ w.length` is vacuously a word period of `w`. -/
theorem hasWordPeriod_of_length_le {p : ℕ} {w : List α} (h : w.length ≤ p) :
    w.HasWordPeriod p := fun _ hi ↦ by omega

/-- Taking a prefix of length `n` preserves word period `p`. -/
theorem HasWordPeriod.take {p : ℕ} {w : List α} (hw : w.HasWordPeriod p) (n : ℕ) :
    (w.take n).HasWordPeriod p := fun i hi ↦ by
  rw [getElem_take, getElem_take]
  exact hw i (lt_of_lt_of_le hi (length_take_le' n w))

/-- Dropping `n` initial entries preserves word period `p`. -/
theorem HasWordPeriod.drop {p : ℕ} {w : List α} (hw : w.HasWordPeriod p) (n : ℕ) :
    (w.drop n).HasWordPeriod p := fun i hi ↦ by
  rw [length_drop] at hi
  rw [getElem_drop, getElem_drop]
  have hadd : n + (i + p) = (n + i) + p := by omega
  simpa only [hadd] using hw (n + i) (by omega)

/-- Every contiguous infix (factor) of a word with period `p` also has period `p`. -/
theorem HasWordPeriod.of_infix {p : ℕ} {u w : List α} (hw : w.HasWordPeriod p) (huw : u <:+: w) :
    u.HasWordPeriod p := by
  obtain ⟨s, t, rfl⟩ := huw
  have h1 : ((s ++ u ++ t).drop s.length).HasWordPeriod p := hw.drop s.length
  rw [append_assoc, drop_left] at h1
  simpa using h1.take u.length

/-- Every prefix of a word with period `p` also has period `p`. -/
theorem HasWordPeriod.of_prefix {p : ℕ} {u w : List α} (hw : w.HasWordPeriod p) (huw : u <+: w) :
    u.HasWordPeriod p :=
  hw.of_infix huw.isInfix

/-- Every suffix of a word with period `p` also has period `p`. -/
theorem HasWordPeriod.of_suffix {p : ℕ} {u w : List α} (hw : w.HasWordPeriod p) (huw : u <:+ w) :
    u.HasWordPeriod p :=
  hw.of_infix huw.isInfix

/-- Reversing a word preserves word period `p`. -/
theorem HasWordPeriod.reverse {p : ℕ} {w : List α} (hw : w.HasWordPeriod p) :
    w.reverse.HasWordPeriod p := fun i hi ↦ by
  rw [length_reverse] at hi
  rw [getElem_reverse, getElem_reverse]
  have hj : (w.length - 1 - (i + p)) + p = w.length - 1 - i := by omega
  simpa only [hj] using (hw (w.length - 1 - (i + p)) (by omega)).symm

/-- A reversed word has period `p` if and only if the original word has period `p`. -/
@[simp]
theorem hasWordPeriod_reverse_iff {p : ℕ} {w : List α} :
    w.reverse.HasWordPeriod p ↔ w.HasWordPeriod p :=
  ⟨fun h ↦ by simpa using h.reverse, HasWordPeriod.reverse⟩

/-- Mapping a function entrywise preserves any word period `p`. -/
theorem HasWordPeriod.map {β : Type*} {p : ℕ} {w : List α} (hw : w.HasWordPeriod p) (f : α → β) :
    (w.map f).HasWordPeriod p := fun i hi ↦ by
  rw [length_map] at hi
  rw [getElem_map, getElem_map, hw i hi]

/-- If `w` has positive word period `p > 0`, every entry `w[i]` (`i < w.length`) agrees with the
residue entry `w[i % p]`. -/
theorem HasWordPeriod.getElem_eq_getElem_mod {p : ℕ} {w : List α} (hp : 0 < p)
    (hw : w.HasWordPeriod p) (i : ℕ) (hi : i < w.length) :
    w[i] = w[i % p]'(lt_of_le_of_lt (Nat.mod_le i p) hi) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hlt : i < p
    · simp [Nat.mod_eq_of_lt hlt]
    · have hip : p ≤ i := Nat.le_of_not_lt hlt
      have hsub : (i - p) + p = i := Nat.sub_add_cancel hip
      have hstep : w[i] = w[i - p]'(by omega) := by simpa only [hsub] using hw (i - p) (by omega)
      have hmod : (i - p) % p = i % p := by conv_rhs => rw [← hsub, Nat.add_mod_right]
      rw [hstep, ih (i - p) (by omega) (by omega)]
      simp only [hmod]

private lemma length_pos_of_lt_length_replicate_flatten {m i : ℕ} {u : List α}
    (hi : i < (List.replicate m u).flatten.length) : 0 < u.length := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hlen : (List.replicate m u).flatten.length = 0 := by simp [length_flatten, h0]
  omega

private lemma getElem_replicate_flatten (m : ℕ) (u : List α) {i : ℕ}
    (hi : i < (List.replicate m u).flatten.length) :
    (List.replicate m u).flatten[i] =
      u[i % u.length]'(Nat.mod_lt i (length_pos_of_lt_length_replicate_flatten hi)) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have hlen : (List.replicate (m + 1) u).flatten.length =
        u.length + (List.replicate m u).flatten.length := by simp [replicate_succ, flatten_cons]
    have hcons : (List.replicate (m + 1) u).flatten = u ++ (List.replicate m u).flatten := by
      rw [replicate_succ, flatten_cons]
    by_cases hiu : i < u.length
    · simp only [hcons, getElem_append_left hiu, Nat.mod_eq_of_lt hiu]
    · have hi' : u.length ≤ i := Nat.le_of_not_lt hiu
      have him : i - u.length < (List.replicate m u).flatten.length := by omega
      have hmod : (i - u.length) % u.length = i % u.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hi', Nat.add_mod_right]
      simp only [hcons, getElem_append_right hi', ih him, hmod]

/-- For every word `u : List α` and natural number `m : ℕ`, the `m`-fold concatenation
`(List.replicate m u).flatten` has word period `u.length`. -/
theorem hasWordPeriod_replicate_flatten (m : ℕ) (u : List α) :
    (List.replicate m u).flatten.HasWordPeriod u.length := fun i hi ↦ by
  rw [getElem_replicate_flatten m u hi, getElem_replicate_flatten m u (by omega)]
  simp [Nat.add_mod_right]

/-- If `w` has word period `p` and `p` divides `w.length`, then `w` is the `(w.length / p)`-fold
concatenation of its prefix `w.take p` (handling `p = 0` and `w = []` without side conditions). -/
theorem eq_replicate_flatten_take_of_hasWordPeriod {p : ℕ} {w : List α}
    (hw : w.HasWordPeriod p) (hdvd : p ∣ w.length) :
    w = (List.replicate (w.length / p) (w.take p)).flatten := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Nat.zero_dvd, length_eq_zero_iff] at hdvd
    simp [hdvd]
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    by_cases hw0 : w = []
    · simp [hw0]
    · have hp_le : p ≤ w.length := Nat.le_of_dvd (length_pos_iff.mpr hw0) hdvd
      have htake_len : (w.take p).length = p := length_take_of_le hp_le
      have hflat_len : (List.replicate (w.length / p) (w.take p)).flatten.length = w.length := by
        simp [length_flatten, htake_len, Nat.div_mul_cancel hdvd]
      refine ext_getElem hflat_len.symm fun i hi₁ hi₂ ↦ ?_
      rw [hw.getElem_eq_getElem_mod hp i hi₁, getElem_replicate_flatten _ _ hi₂]
      simp only [htake_len, getElem_take]

private lemma fine_wilf_orbit_lt {p₀ q₀ t : ℕ} (hp₀ : 2 ≤ p₀) (hq₀ : 2 ≤ q₀)
    (hcop : Nat.Coprime p₀ (p₀ + q₀)) (ht : t < p₀ + q₀ - 1) :
    (p₀ - 1 + t * p₀) % (p₀ + q₀) < p₀ + q₀ - 1 := by
  set N := p₀ + q₀
  have hmod_lt : (p₀ - 1 + t * p₀) % N < N := Nat.mod_lt _ (by omega)
  by_contra hge
  have heq : (p₀ - 1 + t * p₀) % N = N - 1 := by omega
  have hdiv : N ∣ (t + 1) * p₀ := by
    have hadd : p₀ - 1 + t * p₀ + 1 = (t + 1) * p₀ := by rw [Nat.add_one_mul]; omega
    have hm : ((p₀ - 1 + t * p₀) + 1) % N = 0 := by
      rw [Nat.add_mod, heq, Nat.mod_eq_of_lt (by omega : 1 < N)]
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero (hadd ▸ hm)
  have hle_N : N ≤ t + 1 := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hdiv)
  omega

private lemma fine_wilf_orbit_surjective {p₀ q₀ : ℕ} (hp₀ : 2 ≤ p₀) (hq₀ : 2 ≤ q₀)
    (hcop : Nat.Coprime p₀ (p₀ + q₀)) :
    Function.Surjective (fun t : Fin (p₀ + q₀ - 1) ↦
      (⟨(p₀ - 1 + t.val * p₀) % (p₀ + q₀),
        fine_wilf_orbit_lt hp₀ hq₀ hcop t.isLt⟩ : Fin (p₀ + q₀ - 1))) := by
  set N := p₀ + q₀
  have hlt_ne {a b : ℕ} (hab : a < b) (hb : b < N - 1) :
      (p₀ - 1 + a * p₀) % N ≠ (p₀ - 1 + b * p₀) % N := by
    intro hmod
    have hmul_mod : a * p₀ ≡ b * p₀ [MOD N] := Nat.ModEq.add_left_cancel' (p₀ - 1) hmod
    have hdvd_diff : N ∣ (b - a) * p₀ := by
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right p₀ hab.le)] at hmul_mod
      rwa [← Nat.sub_mul] at hmul_mod
    have hle_sub : N ≤ b - a := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hdvd_diff)
    omega
  refine Finite.surjective_of_injective fun t₁ t₂ h12 ↦ Fin.ext ?_
  have hmod := congrArg Fin.val h12
  rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
  · exact absurd hmod (hlt_ne hlt t₂.isLt)
  · exact heq
  · exact absurd hmod.symm (hlt_ne hgt t₁.isLt)

/-- **Fine–Wilf Periodicity Theorem**: if a finite word `w : List α` has positive periods `p > 0`
and `q > 0` and satisfies the length bound `p + q - Nat.gcd p q ≤ w.length`, then `w` also has
word period `Nat.gcd p q`. -/
theorem HasWordPeriod.gcd {p q : ℕ} {w : List α} (hp : 0 < p) (hq : 0 < q)
    (hwp : w.HasWordPeriod p) (hwq : w.HasWordPeriod q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) :
    w.HasWordPeriod (Nat.gcd p q) := by
  set d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hdp : d ∣ p := Nat.gcd_dvd_left p q
  have hdq : d ∣ q := Nat.gcd_dvd_right p q
  set p₀ := p / d
  set q₀ := q / d
  have hp_eq : p = p₀ * d := (Nat.div_mul_cancel hdp).symm
  have hq_eq : q = q₀ * d := (Nat.div_mul_cancel hdq).symm
  have hp₀_pos : 0 < p₀ := Nat.div_pos (Nat.le_of_dvd hp hdp) hd_pos
  have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
  by_cases hp₀1 : p₀ = 1
  · rwa [show d = p by rw [hp_eq, hp₀1, one_mul]]
  by_cases hq₀1 : q₀ = 1
  · rwa [show d = q by rw [hq_eq, hq₀1, one_mul]]
  have hp₀_ge : 2 ≤ p₀ := by omega
  have hq₀_ge : 2 ≤ q₀ := by omega
  set N := p₀ + q₀
  have hcop_pN : Nat.Coprime p₀ N :=
    (Nat.coprime_self_add_right (m := p₀) (n := q₀)).mpr (Nat.coprime_div_gcd_div_gcd hd_pos)
  have hbound : (N - 1) * d = p + q - d := by
    simpa only [N, hp_eq, hq_eq, one_mul] using
      (by rw [Nat.sub_mul, Nat.add_mul] : (p₀ + q₀ - 1) * d = p₀ * d + q₀ * d - 1 * d)
  have hidx_bound (k r : ℕ) (hk : k < N - 1) (hr : r < d) : k * d + r < w.length := by
    have hle_mul : (k + 1) * d ≤ (N - 1) * d := Nat.mul_le_mul_right d hk
    rw [Nat.add_one_mul] at hle_mul
    omega
  have hconst_orbit (r : ℕ) (hr : r < d) (t : ℕ) (ht : t < N - 1) :
      w[((p₀ - 1 + t * p₀) % N) * d + r]'(hidx_bound _ r
        (fine_wilf_orbit_lt hp₀_ge hq₀_ge hcop_pN ht) hr) =
      w[(p₀ - 1) * d + r]'(hidx_bound _ r (by omega) hr) := by
    induction t with
    | zero => simp only [zero_mul, add_zero, Nat.mod_eq_of_lt (by omega : p₀ - 1 < N)]
    | succ t ih =>
      have ht_lt : t < N - 1 := by omega
      set kt := (p₀ - 1 + t * p₀) % N
      have hkt : kt < N - 1 := fine_wilf_orbit_lt hp₀_ge hq₀_ge hcop_pN ht_lt
      have hkt_add : (p₀ - 1 + (t + 1) * p₀) % N = (kt + p₀) % N := by
        have hrew : p₀ - 1 + (t + 1) * p₀ = (p₀ - 1 + t * p₀) + p₀ := by
          rw [Nat.add_one_mul]; omega
        rw [hrew]
        exact Nat.ModEq.add_right p₀ (Nat.mod_modEq (p₀ - 1 + t * p₀) N).symm
      have hkt_ne : kt ≠ q₀ - 1 := fun heq ↦ by
        have hnext := fine_wilf_orbit_lt hp₀_ge hq₀_ge hcop_pN ht
        rw [hkt_add, heq, show q₀ - 1 + p₀ = N - 1 by omega,
          Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hnext
        omega
      by_cases hle : kt ≤ q₀ - 2
      · have hnext_eq : (p₀ - 1 + (t + 1) * p₀) % N = kt + p₀ := by
          rw [hkt_add, Nat.mod_eq_of_lt (by omega : kt + p₀ < N)]
        have hidx : (kt + p₀) * d + r = (kt * d + r) + p := by rw [Nat.add_mul, hp_eq]; omega
        have hstep : w[(kt + p₀) * d + r]'(hidx_bound _ r (by omega) hr) =
            w[kt * d + r]'(hidx_bound _ r hkt hr) := by
          simpa only [hidx] using hwp (kt * d + r) (hidx ▸ hidx_bound _ r (by omega) hr)
        simpa only [hnext_eq] using hstep.trans (ih ht_lt)
      · have hge : q₀ ≤ kt := by omega
        have hnext_eq : (p₀ - 1 + (t + 1) * p₀) % N = kt - q₀ := by
          rw [hkt_add, show kt + p₀ = (kt - q₀) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : kt - q₀ < N)]
        have hidx : (kt - q₀) * d + r + q = kt * d + r := by
          have : (kt - q₀) * d + q₀ * d = kt * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge]
          omega
        have hstep : w[kt * d + r]'(hidx_bound _ r hkt hr) =
            w[(kt - q₀) * d + r]'(hidx_bound _ r (by omega) hr) := by
          simpa only [hidx] using hwq ((kt - q₀) * d + r) (hidx.symm ▸ hidx_bound _ r hkt hr)
        simpa only [hnext_eq] using hstep.symm.trans (ih ht_lt)
  have hd_lt_len : d < w.length := by
    have : 2 * d ≤ p := hp_eq ▸ Nat.mul_le_mul_right d hp₀_ge
    have : 2 * d ≤ q := hq_eq ▸ Nat.mul_le_mul_right d hq₀_ge
    omega
  have hκ_surj := fine_wilf_orbit_surjective hp₀_ge hq₀_ge hcop_pN
  have hmod_init (i : ℕ) (hi : i < p + q - d) :
      w[i]'(lt_of_lt_of_le hi hlen) = w[i % d]'(lt_trans (Nat.mod_lt i hd_pos) hd_lt_len) := by
    have hr : i % d < d := Nat.mod_lt i hd_pos
    have hi_eq : (i / d) * d + i % d = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i d
    have hk : i / d < N - 1 := by
      by_contra hge
      have : (N - 1) * d ≤ (i / d) * d := Nat.mul_le_mul_right d (by omega)
      omega
    obtain ⟨t₀, ht₀⟩ := hκ_surj ⟨0, by omega⟩
    obtain ⟨tk, htk⟩ := hκ_surj ⟨i / d, hk⟩
    have h0_val : (p₀ - 1 + t₀.val * p₀) % N = 0 := congrArg Fin.val ht₀
    have hk_val : (p₀ - 1 + tk.val * p₀) % N = i / d := congrArg Fin.val htk
    have h1 := hconst_orbit (i % d) hr tk.val tk.isLt
    have h2 := hconst_orbit (i % d) hr t₀.val t₀.isLt
    simp only [hk_val, hi_eq] at h1
    simp only [h0_val, zero_mul, zero_add] at h2
    exact h1.trans h2.symm
  have hmod_all (i : ℕ) (hi : i < w.length) :
      w[i] = w[i % d]'(lt_trans (Nat.mod_lt i hd_pos) hd_lt_len) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hlt : i < p + q - d
      · exact hmod_init i hlt
      · have hip : p ≤ i := by have := Nat.le_of_dvd hq hdq; omega
        have hsub : (i - p) + p = i := Nat.sub_add_cancel hip
        have hstep : w[i] = w[i - p]'(by omega) := by simpa only [hsub] using hwp (i - p) (by omega)
        have hmod : (i - p) % d = i % d := by
          rw [show i % d = ((i - p) + p₀ * d) % d by rw [← hp_eq, hsub], Nat.add_mul_mod_self_right]
        rw [hstep, ih (i - p) (by omega) (by omega)]
        simp only [hmod]
  intro i hi
  rw [hmod_all (i + d) hi, hmod_all i (by omega)]
  simp only [Nat.add_mod_right]

/-- Modular residue consequence of the Fine–Wilf theorem: under `0 < p`, `0 < q`, periods `p` and
`q`, and `p + q - Nat.gcd p q ≤ w.length`, every entry `w[i]` equals `w[i % Nat.gcd p q]`. -/
theorem HasWordPeriod.getElem_eq_getElem_mod_gcd {p q : ℕ} {w : List α} (hp : 0 < p) (hq : 0 < q)
    (hwp : w.HasWordPeriod p) (hwq : w.HasWordPeriod q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) (i : ℕ) (hi : i < w.length) :
    w[i] = w[i % Nat.gcd p q]'(lt_of_le_of_lt (Nat.mod_le i (Nat.gcd p q)) hi) :=
  (hwp.gcd hp hq hwq hlen).getElem_eq_getElem_mod (Nat.gcd_pos_of_pos_left q hp) i hi

/-- **Sharpness of the Fine–Wilf length threshold**: for any two distinct letters `a ≠ b`, the
three-letter word `[a, b, a]` of length `3 = 2 + 3 - Nat.gcd 2 3 - 1` has periods `2` and `3`,
yet fails to have period `Nat.gcd 2 3 = 1`. -/
theorem hasWordPeriod_pair_three_and_not_one_of_ne {a b : α} (hab : a ≠ b) :
    [a, b, a].length = 2 + 3 - Nat.gcd 2 3 - 1 ∧
      [a, b, a].HasWordPeriod 2 ∧ [a, b, a].HasWordPeriod 3 ∧ ¬ [a, b, a].HasWordPeriod 1 := by
  refine ⟨rfl, fun i hi ↦ ?_, hasWordPeriod_of_length_le (by simp), fun h1 ↦ ?_⟩
  · simp only [length_cons, length_nil, zero_add] at hi
    obtain rfl : i = 0 := by omega
    rfl
  · exact hab (h1 0 (by simp) : ([a, b, a][1]'(by simp)) = ([a, b, a][0]'(by simp))).symm

/-- On any nontrivial alphabet `α`, there exists a word of length `3 = 2 + 3 - Nat.gcd 2 3 - 1`
having periods `2` and `3` but not period `1` (also witnessing that `HasWordPeriod 1` is neither
vacuous nor tautological). -/
theorem exists_hasWordPeriod_two_three_not_one [Nontrivial α] :
    ∃ w : List α, w.length = 2 + 3 - Nat.gcd 2 3 - 1 ∧
      w.HasWordPeriod 2 ∧ w.HasWordPeriod 3 ∧ ¬ w.HasWordPeriod 1 :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨[a, b, a], hasWordPeriod_pair_three_and_not_one_of_ne hab⟩

/-- **Fine–Wilf word-power prefix commutation (`take` form)**: if nonempty words `u, v : List α`
admit powers `(List.replicate m u).flatten` and `(List.replicate n v).flatten` (`1 ≤ m`, `1 ≤ n`)
whose length-`L` prefixes agree for some `L ≥ u.length + v.length - Nat.gcd u.length v.length`
bounded by both power lengths, then with `d = Nat.gcd u.length v.length` and `r = u.take d`, both
`u` and `v` are concatenation powers of `r` and `u ++ v = v ++ u`. -/
theorem replicate_flatten_comm_of_take_eq {u v : List α} {m n L : ℕ}
    (hu : u ≠ []) (hv : v ≠ []) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hL_u : L ≤ (List.replicate m u).flatten.length)
    (hL_v : L ≤ (List.replicate n v).flatten.length)
    (htake : (List.replicate m u).flatten.take L = (List.replicate n v).flatten.take L)
    (hlen : u.length + v.length - Nat.gcd u.length v.length ≤ L) :
    u = (List.replicate (u.length / Nat.gcd u.length v.length)
          (u.take (Nat.gcd u.length v.length))).flatten ∧
      v = (List.replicate (v.length / Nat.gcd u.length v.length)
          (u.take (Nat.gcd u.length v.length))).flatten ∧
      u ++ v = v ++ u := by
  set p := u.length
  set q := v.length
  set d := Nat.gcd p q
  have hp : 0 < p := length_pos_iff.mpr hu
  have hq : 0 < q := length_pos_iff.mpr hv
  have hdp : d ∣ p := Nat.gcd_dvd_left p q
  have hdq : d ∣ q := Nat.gcd_dvd_right p q
  have hd_le_p : d ≤ p := Nat.le_of_dvd hp hdp
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq hdq
  let w := (List.replicate m u).flatten.take L
  have hw_len : w.length = L := length_take_of_le hL_u
  have hw_p : w.HasWordPeriod p := (hasWordPeriod_replicate_flatten m u).take L
  have hw_q : w.HasWordPeriod q := by
    simpa only [w, htake] using (hasWordPeriod_replicate_flatten n v).take L
  have hw_d : w.HasWordPeriod d := hw_p.gcd hp hq hw_q (by omega)
  have hwu : w.take p = u := by
    simp only [w, take_take, Nat.min_eq_left (by omega : p ≤ L)]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
    rw [Nat.add_comm m' 1, replicate_add, replicate_one, flatten_append, flatten_cons,
      flatten_nil, append_nil]
    exact take_left
  have hwv : w.take q = v := by
    have hw_eq : w = (List.replicate n v).flatten.take L := htake
    rw [hw_eq, take_take, Nat.min_eq_left (by omega : q ≤ L)]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    rw [Nat.add_comm n' 1, replicate_add, replicate_one, flatten_append, flatten_cons,
      flatten_nil, append_nil]
    exact take_left
  have hu_period : u.HasWordPeriod d := hwu ▸ hw_d.take p
  have hv_period : v.HasWordPeriod d := hwv ▸ hw_d.take q
  have hv_take : v.take d = u.take d := by
    have hr_eq : u.take d = w.take d := by rw [← hwu, take_take, Nat.min_eq_left hd_le_p]
    rw [← hwv, take_take, Nat.min_eq_left hd_le_q, hr_eq]
  have hu_rep : u = (List.replicate (p / d) (u.take d)).flatten :=
    eq_replicate_flatten_take_of_hasWordPeriod hu_period hdp
  have hv_rep : v = (List.replicate (q / d) (u.take d)).flatten :=
    hv_take ▸ eq_replicate_flatten_take_of_hasWordPeriod hv_period hdq
  refine ⟨hu_rep, hv_rep, ?_⟩
  calc
    u ++ v = (List.replicate (p / d) (u.take d)).flatten ++
        (List.replicate (q / d) (u.take d)).flatten := by rw [← hu_rep, ← hv_rep]
    _ = (List.replicate (p / d + q / d) (u.take d)).flatten := by
      rw [replicate_add, flatten_append]
    _ = (List.replicate (q / d + p / d) (u.take d)).flatten := by rw [add_comm]
    _ = v ++ u := by rw [replicate_add, flatten_append, ← hu_rep, ← hv_rep]

/-- **Fine–Wilf word-power prefix commutation (`commonPrefixLength` form)**: if nonempty words
`u, v : List α` have powers `(List.replicate m u).flatten` and `(List.replicate n v).flatten`
(`1 ≤ m`, `1 ≤ n`) whose longest common prefix has length at least
`u.length + v.length - Nat.gcd u.length v.length`, then `u` and `v` are powers of
`u.take (Nat.gcd u.length v.length)` and commute under `++`. -/
theorem replicate_flatten_comm_of_le_commonPrefixLength [DecidableEq α] {u v : List α} {m n : ℕ}
    (hu : u ≠ []) (hv : v ≠ []) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hpref : u.length + v.length - Nat.gcd u.length v.length ≤
      commonPrefixLength (List.replicate m u).flatten (List.replicate n v).flatten) :
    u = (List.replicate (u.length / Nat.gcd u.length v.length)
          (u.take (Nat.gcd u.length v.length))).flatten ∧
      v = (List.replicate (v.length / Nat.gcd u.length v.length)
          (u.take (Nat.gcd u.length v.length))).flatten ∧
      u ++ v = v ++ u := by
  obtain ⟨hL_u, hL_v, htake⟩ := le_commonPrefixLength_iff.mp hpref
  exact replicate_flatten_comm_of_take_eq hu hv hm hn hL_u hL_v htake le_rfl

end WordPeriod

end List

/-! ### Two-Power Equations and Cyclically Reduced Three-Power Overlap -/

namespace IsFreeGroup

section TwoPower

variable {F : Type*} [Group F] [IsFreeGroup F]

/-- In any free group `F`, if `x ^ m = y ^ n` for nonzero integers `m, n : ℤ`, then `x` and `y`
commute. -/
theorem commute_of_zpow_eq_zpow {x y : F} {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : x ^ m = y ^ n) : Commute x y := by
  by_cases hx : x = 1
  · subst hx
    simp only [one_zpow] at h
    have hy : y = 1 := by
      by_contra hy
      exact hn ((IsMulTorsionFree.zpow_eq_one_iff_right hy).mp h.symm)
    subst hy
    exact Commute.refl 1
  · have hxm : x ^ m ≠ 1 := fun h1 ↦ hm ((IsMulTorsionFree.zpow_eq_one_iff_right hx).mp h1)
    exact IsFreeGroup.commute_trans (Commute.self_zpow x m) (h ▸ Commute.zpow_self y n) hxm

/-- In any free group `F`, if `x ^ m = y ^ n` for nonzero integers `m, n : ℤ`, then `x` and `y`
are integer powers of a common element `r : F`. -/
theorem exists_common_zpow_of_zpow_eq_zpow {x y : F} {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : x ^ m = y ^ n) : ∃ r : F, ∃ i j : ℤ, x = r ^ i ∧ y = r ^ j :=
  IsFreeGroup.commute_iff_exists_zpow.mp (commute_of_zpow_eq_zpow hm hn h)

/-- Natural-exponent corollary: if `x ^ m = y ^ n` for nonzero natural numbers `m, n : ℕ` in a
free group `F`, then `x` and `y` commute. -/
theorem commute_of_pow_eq_pow {x y : F} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : x ^ m = y ^ n) : Commute x y :=
  commute_of_zpow_eq_zpow (Int.natCast_ne_zero.mpr hm) (Int.natCast_ne_zero.mpr hn)
    (by simpa only [zpow_natCast] using h)

/-- Natural-exponent corollary: if `x ^ m = y ^ n` for nonzero natural numbers `m, n : ℕ` in a
free group `F`, then `x` and `y` are integer powers of a common element `r : F`. -/
theorem exists_common_zpow_of_pow_eq_pow {x y : F} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : x ^ m = y ^ n) : ∃ r : F, ∃ i j : ℤ, x = r ^ i ∧ y = r ^ j :=
  exists_common_zpow_of_zpow_eq_zpow (Int.natCast_ne_zero.mpr hm) (Int.natCast_ne_zero.mpr hn)
    (by simpa only [zpow_natCast] using h)

end TwoPower

end IsFreeGroup

namespace FreeGroup

section CyclicallyReducedNoDec

variable {α : Type*}

private lemma commute_triple_of_two_step {x y z : FreeGroup α} {m n p : ℕ}
    (hx1 : x ≠ 1) (hm : m ≠ 0)
    (hxyz : x ^ m * y ^ n * z ^ p = 1) (hyz : Commute y z) :
    Commute x y ∧ Commute x z ∧ Commute y z := by
  obtain ⟨r, j, k, rfl, rfl⟩ := IsFreeGroup.commute_iff_exists_zpow.mp hyz
  have hyzp : (r ^ j) ^ n * (r ^ k) ^ p = r ^ (j * (n : ℤ) + k * (p : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
  have hxm_eq : x ^ (m : ℤ) = r ^ (-(j * (n : ℤ) + k * (p : ℤ))) := by
    rw [zpow_natCast, zpow_neg]
    have h1 : x ^ m * ((r ^ j) ^ n * (r ^ k) ^ p) = 1 := by simpa only [mul_assoc] using hxyz
    exact mul_eq_one_iff_eq_inv.mp (hyzp ▸ h1)
  have hexp_ne : -(j * (n : ℤ) + k * (p : ℤ)) ≠ 0 := fun h0 ↦ by
    rw [h0, zpow_zero, zpow_natCast] at hxm_eq
    exact hx1 ((pow_eq_one_iff_left hm).mp hxm_eq)
  have hxr : Commute x r :=
    IsFreeGroup.commute_of_zpow_eq_zpow (Int.natCast_ne_zero.mpr hm) hexp_ne hxm_eq
  exact ⟨hxr.zpow_right j, hxr.zpow_right k, hyz⟩

/-- Signed-word reversal-inversion preserves and reflects cyclic reducedness. -/
@[simp]
theorem isCyclicallyReduced_invRev_iff {w : List (α × Bool)} :
    IsCyclicallyReduced (invRev w) ↔ IsCyclicallyReduced w := by
  have h1 (v : List (α × Bool)) (hv : IsCyclicallyReduced v) :
      IsCyclicallyReduced (invRev v) := by
    rw [isCyclicallyReduced_iff] at hv ⊢
    refine ⟨hv.1.invRev, fun a ha b hb hab ↦ ?_⟩
    simp only [invRev, List.getLast?_reverse, List.head?_map, Option.mem_def,
      Option.map_eq_some_iff] at ha
    simp only [invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
      Option.map_eq_some_iff] at hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simp [hv.2 b' hb' a' ha' hab.symm]
  exact ⟨fun h ↦ by simpa [invRev_invRev] using h1 _ h, h1 _⟩

end CyclicallyReducedNoDec

section CyclicallyReducedOverlap

variable {α : Type*} [DecidableEq α]

/-- If `u : FreeGroup α` has cyclically reduced reduced word `u.toWord`, then for every `m : ℕ`
the reduced word of `u ^ m` is the `m`-fold concatenation `(List.replicate m u.toWord).flatten`. -/
theorem toWord_pow_of_isCyclicallyReduced {u : FreeGroup α}
    (hu : IsCyclicallyReduced u.toWord) (m : ℕ) :
    (u ^ m).toWord = (List.replicate m u.toWord).flatten := by
  rw [toWord_pow, (hu.flatten_replicate m).isReduced.reduce_eq]

/-- If `u : FreeGroup α` has cyclically reduced reduced word `u.toWord`, then for every `m : ℕ`
its reduced-word norm satisfies `(u ^ m).norm = m * u.norm`. -/
theorem norm_pow_of_isCyclicallyReduced {u : FreeGroup α}
    (hu : IsCyclicallyReduced u.toWord) (m : ℕ) :
    (u ^ m).norm = m * u.norm := by
  simp only [norm, toWord_pow_of_isCyclicallyReduced hu, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul]

/-- Cyclic reducedness of `toWord` is preserved and reflected by group inversion on
`FreeGroup α`. -/
theorem isCyclicallyReduced_toWord_inv_iff {u : FreeGroup α} :
    IsCyclicallyReduced u⁻¹.toWord ↔ IsCyclicallyReduced u.toWord := by
  rw [toWord_inv, isCyclicallyReduced_invRev_iff]

/-- **Fine–Wilf overlap commutation for cyclically reduced elements**: if `u, v : FreeGroup α`
have cyclically reduced words, `1 ≤ m`, `1 ≤ n`, and the reduced words of `u⁻¹ ^ m` and `v ^ n`
share a common prefix of length at least `u.norm + v.norm - Nat.gcd u.norm v.norm`, then `u` and
`v` commute in `FreeGroup α`. -/
theorem commute_of_isCyclicallyReduced_of_le_commonPrefixLength {u v : FreeGroup α} {m n : ℕ}
    (hu : IsCyclicallyReduced u.toWord) (hv : IsCyclicallyReduced v.toWord)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hpref : u.norm + v.norm - Nat.gcd u.norm v.norm ≤
      List.commonPrefixLength (u⁻¹ ^ m).toWord (v ^ n).toWord) :
    Commute u v := by
  by_cases hu1 : u = 1
  · subst hu1; exact Commute.one_left v
  by_cases hv1 : v = 1
  · subst hv1; exact Commute.one_right u
  have hu_inv_ne : u⁻¹.toWord ≠ [] := toWord_eq_nil_iff.not.mpr (inv_ne_one.mpr hu1)
  have hv_ne : v.toWord ≠ [] := toWord_eq_nil_iff.not.mpr hv1
  obtain ⟨hL_u, hL_v, htake⟩ := List.le_commonPrefixLength_iff.mp hpref
  rw [toWord_pow_of_isCyclicallyReduced (isCyclicallyReduced_toWord_inv_iff.mpr hu) m] at hL_u htake
  rw [toWord_pow_of_isCyclicallyReduced hv n] at hL_v htake
  have hlen_u_inv : u⁻¹.toWord.length = u.norm := by simp [norm]
  have hlen_v : v.toWord.length = v.norm := by rw [norm]
  obtain ⟨-, -, hcomm_words⟩ := List.replicate_flatten_comm_of_take_eq hu_inv_ne hv_ne hm hn
    hL_u hL_v htake (by simpa only [hlen_u_inv, hlen_v] using le_rfl)
  refine Commute.inv_left_iff.mp ((commute_iff_eq u⁻¹ v).mpr ?_)
  simpa only [← mul_mk, mk_toWord] using congrArg mk hcomm_words

private lemma commute_of_pow_mul_pow_mul_pow_eq_one_max_last {x y z : FreeGroup α} {m n p : ℕ}
    (hx : IsCyclicallyReduced x.toWord) (hy : IsCyclicallyReduced y.toWord)
    (hz : IsCyclicallyReduced z.toWord)
    (hm : 4 ≤ m) (hn : 4 ≤ n) (hp : 4 ≤ p)
    (hxyz : x ^ m * y ^ n * z ^ p = 1)
    (hmax_xz : x.norm ≤ z.norm) (hmax_yz : y.norm ≤ z.norm) :
    Commute x y ∧ Commute x z ∧ Commute y z := by
  by_cases hx1 : x = 1
  · subst hx1
    simp only [one_pow, one_mul] at hxyz
    exact ⟨Commute.one_left y, Commute.one_left z,
      IsFreeGroup.commute_of_zpow_eq_zpow (m := n) (n := -p) (by omega) (by omega)
        (by rw [zpow_natCast, zpow_neg, zpow_natCast]; exact mul_eq_one_iff_eq_inv.mp hxyz)⟩
  by_cases hy1 : y = 1
  · subst hy1
    simp only [one_pow, mul_one] at hxyz
    exact ⟨Commute.one_right x,
      IsFreeGroup.commute_of_zpow_eq_zpow (m := m) (n := -p) (by omega) (by omega)
        (by rw [zpow_natCast, zpow_neg, zpow_natCast]; exact mul_eq_one_iff_eq_inv.mp hxyz),
      Commute.one_left z⟩
  by_cases hz1 : z = 1
  · subst hz1
    simp only [one_pow, mul_one] at hxyz
    exact ⟨IsFreeGroup.commute_of_zpow_eq_zpow (m := m) (n := -n) (by omega) (by omega)
        (by rw [zpow_natCast, zpow_neg, zpow_natCast]; exact mul_eq_one_iff_eq_inv.mp hxyz),
      Commute.one_right x, Commute.one_right y⟩
  set a := x.norm
  set b := y.norm
  set c := z.norm
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (norm_eq_zero.not.mpr hx1)
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero (norm_eq_zero.not.mpr hy1)
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero (norm_eq_zero.not.mpr hz1)
  set X := x ^ m
  set Y := y ^ n
  set Z := z ^ p
  have hX_norm : X.norm = m * a := norm_pow_of_isCyclicallyReduced hx m
  have hY_norm : Y.norm = n * b := norm_pow_of_isCyclicallyReduced hy n
  have hZ_norm : Z.norm = p * c := norm_pow_of_isCyclicallyReduced hz p
  have hXY_eq : X⁻¹⁻¹ * Y = Z⁻¹ := by rw [inv_inv]; exact mul_eq_one_iff_eq_inv.mp hxyz
  have hYZ_eq : Y⁻¹⁻¹ * Z = X⁻¹ := by
    rw [inv_inv]
    have hyzx : Y * Z * X = 1 := by
      calc Y * Z * X = X⁻¹ * (X * Y * Z) * X := by group
        _ = 1 := by rw [hxyz]; group
    exact mul_eq_one_iff_eq_inv.mp (by simpa only [mul_assoc] using hyzx)
  have hZX_eq : Z⁻¹⁻¹ * X = Y⁻¹ := by
    rw [inv_inv]
    have hzxy : Z * X * Y = 1 := by
      calc Z * X * Y = (X * Y)⁻¹ * (X * Y * Z) * (X * Y) := by group
        _ = 1 := by rw [hxyz]; group
    exact mul_eq_one_iff_eq_inv.mp (by simpa only [mul_assoc] using hzxy)
  have h_gromov_xy := norm_inv_mul_add_two_mul_commonPrefixLength X⁻¹ Y
  have h_gromov_yz := norm_inv_mul_add_two_mul_commonPrefixLength Y⁻¹ Z
  have h_gromov_zx := norm_inv_mul_add_two_mul_commonPrefixLength Z⁻¹ X
  rw [hXY_eq, norm_inv_eq, norm_inv_eq, hX_norm, hY_norm, hZ_norm] at h_gromov_xy
  rw [hYZ_eq, norm_inv_eq, norm_inv_eq, hX_norm, hY_norm, hZ_norm] at h_gromov_yz
  rw [hZX_eq, norm_inv_eq, norm_inv_eq, hX_norm, hY_norm, hZ_norm] at h_gromov_zx
  have hgcd_bc : 1 ≤ Nat.gcd b c := Nat.gcd_pos_of_pos_left c hb_pos
  have hgcd_ca : 1 ≤ Nat.gcd c a := Nat.gcd_pos_of_pos_left a hc_pos
  have h4c_le : 4 * c ≤ p * c := Nat.mul_le_mul_right c hp
  have h_pigeon : b + c - Nat.gcd b c ≤ List.commonPrefixLength Y⁻¹.toWord Z.toWord ∨
      c + a - Nat.gcd c a ≤ List.commonPrefixLength Z⁻¹.toWord X.toWord := by omega
  rcases h_pigeon with hyz_ov | hzx_ov
  · refine commute_triple_of_two_step hx1 (by omega) hxyz ?_
    exact commute_of_isCyclicallyReduced_of_le_commonPrefixLength (m := n) (n := p) hy hz
      (by omega) (by omega) (by simpa only [inv_pow] using hyz_ov)
  · have hzx_comm : Commute z x :=
      commute_of_isCyclicallyReduced_of_le_commonPrefixLength (m := p) (n := m) hz hx
        (by omega) (by omega) (by simpa only [inv_pow] using hzx_ov)
    have hyzx : y ^ n * z ^ p * x ^ m = 1 := by
      calc y ^ n * z ^ p * x ^ m = (x ^ m)⁻¹ * (x ^ m * y ^ n * z ^ p) * x ^ m := by group
        _ = 1 := by rw [hxyz]; group
    obtain ⟨hyz_c, hyx_c, hzx_c⟩ := commute_triple_of_two_step hy1 (by omega) hyzx hzx_comm
    exact ⟨hyx_c.symm, hzx_c.symm, hyz_c⟩

/-- **High-exponent cyclically reduced three-power theorem**: if `x, y, z : FreeGroup α` have
cyclically reduced words and satisfy `x ^ m * y ^ n * z ^ p = 1` with `4 ≤ m`, `4 ≤ n`, and
`4 ≤ p`, then `x`, `y`, and `z` commute pairwise. -/
theorem commute_of_pow_mul_pow_mul_pow_eq_one_of_isCyclicallyReduced {x y z : FreeGroup α}
    {m n p : ℕ}
    (hx : IsCyclicallyReduced x.toWord) (hy : IsCyclicallyReduced y.toWord)
    (hz : IsCyclicallyReduced z.toWord)
    (hm : 4 ≤ m) (hn : 4 ≤ n) (hp : 4 ≤ p)
    (hxyz : x ^ m * y ^ n * z ^ p = 1) :
    Commute x y ∧ Commute x z ∧ Commute y z := by
  by_cases hxz : x.norm ≤ z.norm ∧ y.norm ≤ z.norm
  · exact commute_of_pow_mul_pow_mul_pow_eq_one_max_last hx hy hz hm hn hp hxyz hxz.1 hxz.2
  by_cases hyx : y.norm ≤ x.norm ∧ z.norm ≤ x.norm
  · have hyzx : y ^ n * z ^ p * x ^ m = 1 := by
      calc y ^ n * z ^ p * x ^ m = (x ^ m)⁻¹ * (x ^ m * y ^ n * z ^ p) * x ^ m := by group
        _ = 1 := by rw [hxyz]; group
    obtain ⟨hyz, hyx_c, hzx⟩ :=
      commute_of_pow_mul_pow_mul_pow_eq_one_max_last hy hz hx hn hp hm hyzx hyx.1 hyx.2
    exact ⟨hyx_c.symm, hzx.symm, hyz⟩
  · have hzy : z.norm ≤ y.norm ∧ x.norm ≤ y.norm := by omega
    have hzxy : z ^ p * x ^ m * y ^ n = 1 := by
      calc z ^ p * x ^ m * y ^ n =
            (x ^ m * y ^ n)⁻¹ * (x ^ m * y ^ n * z ^ p) * (x ^ m * y ^ n) := by group
        _ = 1 := by rw [hxyz]; group
    obtain ⟨hzx, hzy_c, hxy⟩ :=
      commute_of_pow_mul_pow_mul_pow_eq_one_max_last hz hx hy hp hm hn hzxy hzy.1 hzy.2
    exact ⟨hxy, hzx.symm, hzy_c.symm⟩

end CyclicallyReducedOverlap

end FreeGroup

/-! ### Lyndon's Square Theorem, Permanence, Limit-Group Transfer, and Obstructions -/

namespace IsFreeGroup

/-- Cyclic parameterization of solutions to `x ^ 2 * y ^ 2 * z ^ 2 = 1` in any free group `F`:
there exist a common root `r : F` and exponents `i, j, k : ℤ` with `x = r ^ i`, `y = r ^ j`,
`z = r ^ k`, and `i + j + k = 0` whenever `r ≠ 1`. -/
theorem exists_common_zpow_of_sq_mul_sq_mul_sq_eq_one {F : Type*} [Group F] [IsFreeGroup F]
    {x y z : F} (h : x ^ 2 * y ^ 2 * z ^ 2 = 1) :
    ∃ r : F, ∃ i j k : ℤ, x = r ^ i ∧ y = r ^ j ∧ z = r ^ k ∧ (r ≠ 1 → i + j + k = 0) := by
  classical
  obtain ⟨hxy, hxz, hyz⟩ := (Group.isVaught_iff F).mp isVaught x y z h
  let H : Subgroup F := Subgroup.closure ({x, y, z} : Set F)
  have hp : ({x, y, z} : Set F).Pairwise Commute := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
    · exact (hab rfl).elim
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact (hab rfl).elim
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact (hab rfl).elim
  have hcomm : IsMulCommutative H := Subgroup.isMulCommutative_closure hp
  have : IsFreeGroup H := Subgroup.isFreeGroupOfIsFreeGroup H
  obtain ⟨r, hr⟩ := H.isCyclic_iff_exists_zpowers_eq.mp
    (IsFreeGroup.isCyclic_iff_isMulCommutative.mpr hcomm)
  have hmem (g : F) (hg : g ∈ ({x, y, z} : Set F)) : g ∈ Subgroup.zpowers r :=
    hr.symm ▸ Subgroup.subset_closure hg
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hmem x (by simp))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hmem y (by simp))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hmem z (by simp))
  refine ⟨r, i, j, k, hi.symm, hj.symm, hk.symm, fun hr1 ↦ ?_⟩
  have hpow : r ^ (2 * (i + j + k)) = 1 := by
    calc r ^ (2 * (i + j + k)) = (r ^ i) ^ (2 : ℤ) * (r ^ j) ^ (2 : ℤ) * (r ^ k) ^ (2 : ℤ) := by
          rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]; congr 1; ring
      _ = x ^ 2 * y ^ 2 * z ^ 2 := by simp [hi, hj, hk]
      _ = 1 := h
  have h2zero := (IsMulTorsionFree.zpow_eq_one_iff_right hr1).mp hpow
  omega

/-- Equivalent Lyndon equation `x ^ 2 * y ^ 2 = z ^ 2` in any free group `F`: `x`, `y`, and `z`
commute pairwise. -/
theorem commute_of_sq_mul_sq_eq_sq {F : Type*} [Group F] [IsFreeGroup F] {x y z : F}
    (h : x ^ 2 * y ^ 2 = z ^ 2) : Commute x y ∧ Commute x z ∧ Commute y z := by
  have h1 : x ^ 2 * y ^ 2 * (z⁻¹) ^ 2 = 1 := by rw [inv_pow, h, mul_inv_cancel]
  obtain ⟨hxy, hxz_inv, hyz_inv⟩ := (Group.isVaught_iff F).mp isVaught x y z⁻¹ h1
  exact ⟨hxy, Commute.inv_right_iff.mp hxz_inv, Commute.inv_right_iff.mp hyz_inv⟩

end IsFreeGroup

namespace FreeGroup

/-- **Exponent sharpness in `FreeGroup α`**: for any two distinct generators `a ≠ b`, the triple
`(of a, of b, (of b)⁻¹ ^ 2 * (of a)⁻¹)` satisfies `(of a) ^ 1 * (of b) ^ 2 * z ^ 1 = 1`, whereas
`of a` and `of b` do not commute. -/
theorem mul_sq_mul_eq_one_and_not_commute_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    of a * of b ^ 2 * ((of b)⁻¹ ^ 2 * (of a)⁻¹) = 1 ∧ ¬ Commute (of a) (of b) :=
  ⟨by group, fun hcomm ↦ hab (eq_of_commute_of_of hcomm)⟩

/-- On any nontrivial alphabet `α`, `FreeGroup α` contains elements `x, y, z` satisfying
`x * y ^ 2 * z = 1` with `¬ Commute x y`. -/
theorem exists_mul_sq_mul_eq_one_and_not_commute {α : Type*} [Nontrivial α] :
    ∃ x y z : FreeGroup α, x * y ^ 2 * z = 1 ∧ ¬ Commute x y :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨of a, of b, (of b)⁻¹ ^ 2 * (of a)⁻¹, mul_sq_mul_eq_one_and_not_commute_of_ne hab⟩

end FreeGroup

namespace Group

/-- Every commutative group satisfies Vaught's square condition. -/
theorem isVaught_of_commGroup (G : Type*) [CommGroup G] : IsVaught G :=
  (isVaught_iff G).mpr fun x y z _ ↦ ⟨Commute.all x y, Commute.all x z, Commute.all y z⟩

/-- Vaught's square condition pulls back along any injective multiplicative homomorphism. -/
theorem IsVaught.of_injective {G : Type u} {H : Type v} [Group G] [Group H] (hH : IsVaught H)
    {F : Type*} [FunLike F G H] [MonoidHomClass F G H] {f : F}
    (hf : Function.Injective f) : IsVaught G := by
  rw [isVaught_iff] at hH ⊢
  intro x y z hxyz
  have hfxyz : f x ^ 2 * f y ^ 2 * f z ^ 2 = 1 := by
    simpa only [map_mul, map_pow, map_one] using congrArg f hxyz
  obtain ⟨hxy, hxz, hyz⟩ := hH (f x) (f y) (f z) hfxyz
  exact ⟨(commute_iff_eq x y).mpr (hf (by simpa only [map_mul] using hxy.eq)),
    (commute_iff_eq x z).mpr (hf (by simpa only [map_mul] using hxz.eq)),
    (commute_iff_eq y z).mpr (hf (by simpa only [map_mul] using hyz.eq))⟩

/-- Every subgroup of a group satisfying Vaught's square condition also satisfies it. -/
theorem IsVaught.subgroup {G : Type*} [Group G] (hG : IsVaught G) (K : Subgroup G) :
    IsVaught K :=
  hG.of_injective K.subtype_injective

/-- The direct product of two groups satisfying Vaught's square condition also satisfies it. -/
theorem IsVaught.prod {G H : Type*} [Group G] [Group H] (hG : IsVaught G) (hH : IsVaught H) :
    IsVaught (G × H) := by
  rw [isVaught_iff] at hG hH ⊢
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ hxyz
  obtain ⟨hxy₁, hxz₁, hyz₁⟩ := hG x₁ y₁ z₁ (congrArg Prod.fst hxyz)
  obtain ⟨hxy₂, hxz₂, hyz₂⟩ := hH x₂ y₂ z₂ (congrArg Prod.snd hxyz)
  exact ⟨Commute.prod hxy₁ hxy₂, Commute.prod hxz₁ hxz₂, Commute.prod hyz₁ hyz₂⟩

/-- Any indexed Cartesian product of groups satisfying Vaught's square condition also satisfies
it. -/
theorem IsVaught.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, IsVaught (G i)) : IsVaught (∀ i, G i) := by
  rw [isVaught_iff]
  intro x y z hxyz
  have hi (i : ι) := (isVaught_iff (G i)).mp (hG i) (x i) (y i) (z i) (congrFun hxyz i)
  exact ⟨(commute_iff_eq x y).mpr (funext fun i ↦ (hi i).1.eq),
    (commute_iff_eq x z).mpr (funext fun i ↦ (hi i).2.1.eq),
    (commute_iff_eq y z).mpr (funext fun i ↦ (hi i).2.2.eq)⟩

/-- Residual permanence of Vaught's square condition: if every nonidentity element of `G` survives
under a homomorphism into some group satisfying `IsVaught`, then `G` itself satisfies `IsVaught`. -/
theorem IsVaught.of_forall_exists_monoidHom {G : Type u} [Group G]
    (h : ∀ g : G, g ≠ 1 →
      ∃ (H : Type v) (inst : Group H), @IsVaught H inst ∧ ∃ φ : @MonoidHom G H _ _, φ g ≠ 1) :
    IsVaught G := by
  rw [isVaught_iff]
  intro x y z hxyz
  have check_comm (g : G)
      (hg : ∀ (H : Type v) [Group H] (φ : G →* H), IsVaught H → φ g = 1) : g = 1 := by
    by_contra hg1
    obtain ⟨H, instH, hVH, φ, hφg⟩ := h g hg1
    exact hφg (hg H φ hVH)
  have map_sq {H : Type v} [Group H] (φ : G →* H) : φ x ^ 2 * φ y ^ 2 * φ z ^ 2 = 1 := by
    simpa only [map_mul, map_pow, map_one] using congrArg φ hxyz
  have hxy : ⁅x, y⁆ = 1 := check_comm ⁅x, y⁆ fun H _ φ hVH ↦ by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact ((isVaught_iff H).mp hVH _ _ _ (map_sq φ)).1
  have hxz : ⁅x, z⁆ = 1 := check_comm ⁅x, z⁆ fun H _ φ hVH ↦ by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact ((isVaught_iff H).mp hVH _ _ _ (map_sq φ)).2.1
  have hyz : ⁅y, z⁆ = 1 := check_comm ⁅y, z⁆ fun H _ φ hVH ↦ by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact ((isVaught_iff H).mp hVH _ _ _ (map_sq φ)).2.2
  exact ⟨commutatorElement_eq_one_iff_commute.mp hxy,
    commutatorElement_eq_one_iff_commute.mp hxz,
    commutatorElement_eq_one_iff_commute.mp hyz⟩

end Group

namespace MulEquiv

/-- Group isomorphisms preserve and reflect Vaught's square condition. -/
theorem isVaught_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsVaught G ↔ Group.IsVaught H :=
  ⟨fun h ↦ h.of_injective e.symm.injective, fun h ↦ h.of_injective e.injective⟩

end MulEquiv

namespace TauCeti.LimitGroup

/-- Every fully residually free group satisfies Vaught's square condition. -/
theorem IsFullyResiduallyFree.isVaught {G : Type u} [Group G] (hG : IsFullyResiduallyFree G) :
    Group.IsVaught G :=
  hG.isResiduallyFree.isVaught

/-- Every finitely generated limit group satisfies Vaught's square condition. -/
theorem IsLimitGroup.isVaught {G : Type u} [Group G] (hG : IsLimitGroup G) :
    Group.IsVaught G :=
  hG.isFullyResiduallyFree.isVaught

end TauCeti.LimitGroup

namespace DihedralGroup

/-- For every `n ≥ 3`, the dihedral group `DihedralGroup n` fails Vaught's square condition:
`sr 0`, `sr 1`, and `1` have trivial squares (`(sr 0)^2 * (sr 1)^2 * 1^2 = 1`), yet `sr 0` and
`sr 1` do not commute. -/
theorem not_isVaught {n : ℕ} (hn : 3 ≤ n) : ¬ Group.IsVaught (DihedralGroup n) := by
  intro hV
  have hsq : (sr 0 : DihedralGroup n) ^ 2 * (sr 1) ^ 2 * (1 : DihedralGroup n) ^ 2 = 1 := by
    simp [sq]
  obtain ⟨hcomm, -, -⟩ := (Group.isVaught_iff (DihedralGroup n)).mp hV (sr 0) (sr 1) 1 hsq
  have hmul : (sr 0 : DihedralGroup n) * sr 1 = sr 1 * sr 0 := hcomm.eq
  simp only [sr_mul_sr, sub_zero, zero_sub] at hmul
  have hr_eq : (1 : ZMod n) = -1 := r.inj hmul
  have h2_zero : ((2 : ℕ) : ZMod n) = 0 := by
    calc ((2 : ℕ) : ZMod n) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [← hr_eq]
      _ = 0 := neg_add_cancel 1
  have hle : n ≤ 2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 n).mp h2_zero)
  omega

end DihedralGroup

namespace Group

/-- Positive non-vacuity witness: there exists a nontrivial nonabelian group (`FreeGroup (Fin 2)`)
satisfying Vaught's square condition. -/
theorem exists_nontrivial_isVaught :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ ¬ IsMulCommutative G ∧ IsVaught G :=
  ⟨FreeGroup (Fin 2), inferInstance, inferInstance,
    fun hc ↦ not_subsingleton (Fin 2) (FreeGroup.isMulCommutative_iff_subsingleton.mp hc),
    IsFreeGroup.isVaught⟩

/-- Negative non-tautology witness: there exists a nontrivial group (`DihedralGroup 3`) failing
Vaught's square condition. -/
theorem exists_nontrivial_not_isVaught :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ ¬ IsVaught G :=
  ⟨DihedralGroup 3, inferInstance, inferInstance, DihedralGroup.not_isVaught (by omega)⟩

end Group
