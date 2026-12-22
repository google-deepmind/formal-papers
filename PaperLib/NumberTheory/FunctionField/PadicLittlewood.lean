module

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.HahnSeries.HEval

import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# The $p$-adic and $p(t)$-adic Littlewood Conjectures and Robertson's Substitution Theorem

Formalizes the classical $p$-adic Littlewood conjecture (de Mathan–Teulié, 2004), its
function-field analogue $p(t)$-LC over $k((T^{-1}))$ built on `LaurentInf`, field-extension
invariance of $t$-LC, and Robertson's polynomial-substitution theorem.

## Main declarations

- `TauCeti.SatisfiesPadicLittlewood`, `TauCeti.PadicLittlewoodConjecture`,
  `TauCeti.satisfiesPadicLittlewood_iff_forall_pos`, `TauCeti.satisfiesPadicLittlewood_rat`
- `LaurentSeries.polyVal`, `LaurentSeries.polyPadicNorm`, `LaurentSeries.padicLittlewoodProd`,
  `LaurentSeries.padicLittlewoodInf`, `LaurentSeries.tAdicLittlewoodInf`,
  `LaurentSeries.SatisfiesPadicLittlewood`, `LaurentSeries.SatisfiesTAdicLittlewood`,
  `LaurentSeries.FunctionFieldPadicLittlewoodConjecture`,
  `LaurentSeries.satisfiesPadicLittlewood_toLaurentInf_ratFunc`,
  `LaurentSeries.tAdicLittlewoodProd_eq_zpow`,
  `LaurentSeries.le_tAdicLittlewoodInf_of_forall_infDeg`
- `LaurentSeries.mapLaurent`, `LaurentSeries.tAdicLittlewoodInf_map_eq`
- `LaurentSeries.substInv`, `LaurentSeries.infDeg_substInv`,
  `LaurentSeries.toLaurentInf_comp_mul_substInv`,
  `LaurentSeries.padicLittlewoodInf_substInv_eq_pow`,
  `LaurentSeries.padicLittlewoodInf_substInv_eq_zpow`,
  `LaurentSeries.not_satisfiesPadicLittlewood_substInv`

## References

* Samuel Garrett, Steven Robertson, *Counterexamples to the $p(t)$-adic Littlewood Conjecture
  Over Small Finite Fields*, arXiv:2405.14454 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped LaurentSeries PowerSeries Polynomial

/-! ### Classical `p`-adic Littlewood Conjecture -/
namespace TauCeti
/-- Real `α` satisfies `p`-LC if $\inf_{n \ge 1} n |n|_p |\langle n \alpha \rangle| = 0$. -/
def SatisfiesPadicLittlewood (p : ℕ) (α : ℝ) : Prop := sInf (Set.range (fun n : ℕ+ ↦
  (n : ℝ) * (p : ℝ) ^ (-(padicValNat p n : ℤ)) * |(n : ℝ) * α - round ((n : ℝ) * α)|)) = 0

lemma satisfiesPadicLittlewood_def (p : ℕ) (α : ℝ) : SatisfiesPadicLittlewood p α ↔
    sInf (Set.range (fun n : ℕ+ ↦ (n : ℝ) * (p : ℝ) ^ (-(padicValNat p n : ℤ)) *
      |(n : ℝ) * α - round ((n : ℝ) * α)|)) = 0 := Iff.rfl

/-- **The $p$-adic Littlewood Conjecture** (de Mathan–Teulié, 2004). -/
def PadicLittlewoodConjecture : Prop := ∀ (p : ℕ), p.Prime → ∀ α : ℝ, SatisfiesPadicLittlewood p α

lemma padicLittlewoodConjecture_def : PadicLittlewoodConjecture ↔
    ∀ (p : ℕ), p.Prime → ∀ α : ℝ, SatisfiesPadicLittlewood p α := Iff.rfl

/-- Equivalence between `SatisfiesPadicLittlewood p α` and its $\varepsilon$-$n$ formulation. -/
theorem satisfiesPadicLittlewood_iff_forall_pos {p : ℕ} {α : ℝ} :
    SatisfiesPadicLittlewood p α ↔ ∀ ε > (0 : ℝ), ∃ n : ℕ, 0 < n ∧
      (n : ℝ) * (p : ℝ) ^ (-(padicValNat p n : ℤ)) * |(n : ℝ) * α - round ((n : ℝ) * α)| < ε := by
  let f : ℕ+ → ℝ := fun n ↦
    (n : ℝ) * (p : ℝ) ^ (-(padicValNat p n : ℤ)) * |(n : ℝ) * α - round ((n : ℝ) * α)|
  have hf : ∀ n : ℕ+, 0 ≤ f n := fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n.val) (zpow_nonneg (Nat.cast_nonneg p) _))
        (abs_nonneg _)
  rw [satisfiesPadicLittlewood_def]
  refine ⟨fun hs ε hε ↦ ?_, fun h ↦ le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨n, hn⟩ ↦ hn ▸ hf n)⟩
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) (hs ▸ hε)
    exact ⟨n.val, n.property, hn⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨n, hn, hfn⟩ := h ε hε; rw [zero_add]
    exact (csInf_le ⟨0, Set.forall_mem_range.mpr hf⟩ ⟨⟨n, hn⟩, rfl⟩).trans hfn.le

/-- Every rational number unconditionally satisfies the $p$-adic Littlewood property. -/
theorem satisfiesPadicLittlewood_rat (p : ℕ) (r : ℚ) : SatisfiesPadicLittlewood p (r : ℝ) := by
  rw [satisfiesPadicLittlewood_iff_forall_pos]; refine fun ε hε ↦ ⟨r.den, r.den_pos, ?_⟩
  have hmul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num r
  simpa [hmul, round_intCast] using hε

theorem satisfiesPadicLittlewood_of_padicLittlewoodConjecture (h : PadicLittlewoodConjecture)
    {p : ℕ} (hp : p.Prime) (α : ℝ) : SatisfiesPadicLittlewood p α := h p hp α

/-- Active positive witness: `1 / 3` satisfies `2`-LC. -/
theorem satisfiesPadicLittlewood_two_one_third :
    SatisfiesPadicLittlewood 2 ((1 / 3 : ℚ) : ℝ) := satisfiesPadicLittlewood_rat 2 (1 / 3)

/-- Negative sharpness witness at `p = 1`: $\sqrt{2}$ fails `1`-LC. -/
theorem not_satisfiesPadicLittlewood_one_sqrt_two : ¬ SatisfiesPadicLittlewood 1 √2 := by
  intro h; obtain ⟨c, hc, hsqrt⟩ := badlyApproximable_iff.mp badlyApproximable_sqrt_two
  obtain ⟨n, hn, hlt⟩ := (satisfiesPadicLittlewood_iff_forall_pos.mp h) c hc
  rw [show padicValNat 1 n = 0 from by rw [Nat.padicValNat_def]; exact
    multiplicity_eq_zero_of_not_finiteMultiplicity fun ⟨_, hk⟩ ↦ hk (by simp)] at hlt
  simp only [Nat.cast_zero, neg_zero, zpow_zero, Nat.cast_one, mul_one] at hlt
  exact (hsqrt n hn).not_gt hlt

/-- Negative sharpness witness at `p = 0`: $\sqrt{2}$ fails `0`-LC. -/
theorem not_satisfiesPadicLittlewood_zero_sqrt_two : ¬ SatisfiesPadicLittlewood 0 √2 := by
  intro h; obtain ⟨c, hc, hsqrt⟩ := badlyApproximable_iff.mp badlyApproximable_sqrt_two
  obtain ⟨n, hn, hlt⟩ := (satisfiesPadicLittlewood_iff_forall_pos.mp h) c hc
  rw [show padicValNat 0 n = 0 from by rw [Nat.padicValNat_def]; exact
    multiplicity_eq_of_emultiplicity_eq_some (emultiplicity_eq_zero.mpr (by simpa using hn.ne'))]
    at hlt
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hlt; exact (hsqrt n hn).not_gt hlt
end TauCeti

/-! ### Polynomial `p(t)`-adic valuation and norm -/
namespace LaurentSeries
private noncomputable def toInf (k : Type*) [Field k] : k[X] →+* LaurentSeries k :=
  (RatFunc.toLaurentInf k).toRingHom.comp (algebraMap k[X] (RatFunc k))

private lemma toInf_apply {k : Type*} [Field k] (P : k[X]) :
    toInf k P = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) P) := rfl

section PolyVal
variable {k : Type*} [Field k]
/-- The $p$-adic polynomial valuation $\nu_p(N) \in \mathbb{N}$ on $k[X]$. -/
noncomputable def polyVal (p N : k[X]) : ℕ := multiplicity p N

lemma polyVal_def (p N : k[X]) : polyVal p N = multiplicity p N := rfl

@[simp, grind =] theorem polyVal_zero_right (p : k[X]) : polyVal p 0 = 0 :=
  multiplicity_eq_zero_of_not_finiteMultiplicity fun ⟨_, hn⟩ ↦ hn (dvd_zero _)

theorem polyVal_of_natDegree_eq_zero {p : k[X]} (hp : p.natDegree = 0) (N : k[X]) :
    polyVal p N = 0 := by
  rw [polyVal_def]; rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne N 0 with rfl | hN
    · exact multiplicity_eq_zero_of_not_finiteMultiplicity fun ⟨_, hn⟩ ↦ hn (dvd_zero _)
    · exact multiplicity_eq_of_emultiplicity_eq_some
        (emultiplicity_eq_zero.mpr fun hd ↦ hN (zero_dvd_iff.mp hd))
  · have hu : IsUnit p := Polynomial.isUnit_iff.mpr ⟨p.coeff 0,
      by rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hp0; simpa using hp0,
      (Polynomial.eq_C_of_natDegree_eq_zero hp).symm⟩
    exact multiplicity_eq_zero_of_not_finiteMultiplicity fun ⟨_, hn⟩ ↦ hn (hu.pow _).dvd

theorem pow_polyVal_dvd (p N : k[X]) : p ^ polyVal p N ∣ N := pow_multiplicity_dvd p N

theorem not_pow_succ_polyVal_dvd {p N : k[X]} (hp : 0 < p.natDegree) (hN : N ≠ 0) :
    ¬ p ^ (polyVal p N + 1) ∣ N :=
  (FiniteMultiplicity.of_not_isUnit (Polynomial.not_isUnit_of_natDegree_pos p hp)
    hN).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

theorem polyVal_eq_iff {p N : k[X]} (hp : 0 < p.natDegree) (hN : N ≠ 0) {e : ℕ} :
    polyVal p N = e ↔ p ^ e ∣ N ∧ ¬ p ^ (e + 1) ∣ N :=
  ⟨fun h ↦ h ▸ ⟨pow_polyVal_dvd p N, not_pow_succ_polyVal_dvd hp hN⟩, fun ⟨hd, hnd⟩ ↦ le_antisymm
    (by_contra fun hlt ↦ hnd ((pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))).trans
      (pow_polyVal_dvd p N))) (by_contra fun hlt ↦ not_pow_succ_polyVal_dvd hp hN
        ((pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))).trans hd))⟩

theorem pow_dvd_iff_le_polyVal {p N : k[X]} (hp : 0 < p.natDegree) (hN : N ≠ 0) {e : ℕ} :
    p ^ e ∣ N ↔ e ≤ polyVal p N :=
  ⟨fun h ↦ by_contra fun hlt ↦ not_pow_succ_polyVal_dvd hp hN
      ((pow_dvd_pow p (Nat.lt_of_not_ge hlt)).trans h),
   fun h ↦ (pow_dvd_pow p h).trans (pow_polyVal_dvd p N)⟩

theorem polyVal_mul_pow {p N : k[X]} (hp : 0 < p.natDegree) (hN : N ≠ 0) (m : ℕ) :
    polyVal p (p ^ m * N) = m + polyVal p N := by
  have hp0 := Polynomial.ne_zero_of_natDegree_gt hp
  rw [polyVal_eq_iff hp (mul_ne_zero (pow_ne_zero m hp0) hN)]
  refine ⟨pow_add p m _ ▸ mul_dvd_mul_left (p ^ m) (pow_polyVal_dvd p N), ?_⟩
  rw [add_assoc, pow_add, mul_dvd_mul_iff_left (pow_ne_zero m hp0)]
  exact not_pow_succ_polyVal_dvd hp hN

theorem polyVal_pow_mul {p N : k[X]} (hp : 0 < p.natDegree) (hN : N ≠ 0) (m : ℕ) :
    polyVal p (N * p ^ m) = polyVal p N + m := by rw [mul_comm, polyVal_mul_pow hp hN m, add_comm]

@[simp, grind =] theorem polyVal_X_eq_natTrailingDegree (N : k[X]) :
    polyVal (Polynomial.X : k[X]) N = N.natTrailingDegree := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  rw [polyVal_eq_iff (by simp) hN]
  refine ⟨Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd, ?_⟩
  rw [Polynomial.X_pow_dvd_iff]; push Not
  exact ⟨N.natTrailingDegree, Nat.lt_succ_self _, Polynomial.coeff_natTrailingDegree_ne_zero.mpr hN⟩

theorem exists_eq_X_pow_mul_coeff_zero_ne_zero {N : k[X]} (hN : N ≠ 0) :
    ∃ M : k[X], M.coeff 0 ≠ 0 ∧ N = Polynomial.X ^ N.natTrailingDegree * M := by
  obtain ⟨M, hM⟩ := Polynomial.X_pow_dvd_iff.mpr fun (d : ℕ) hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := N) hd
  refine ⟨M, fun h0 ↦ Polynomial.coeff_natTrailingDegree_ne_zero.mpr hN
    (Polynomial.X_pow_dvd_iff.mp ?_ N.natTrailingDegree (Nat.lt_succ_self _)), hM⟩
  rw [pow_succ]; conv_rhs => rw [hM]
  exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr h0)
end PolyVal

section PolyPadicNorm
variable {k : Type*} [Field k]
/-- The $p(t)$-adic norm $|N|_{p(t)} = q^{-\deg(p) \nu_p(N)}$ (with $|0|_{p(t)} = 0$) on $k[T]$. -/
noncomputable def polyPadicNorm (q : ℝ) (p N : k[X]) : ℝ :=
  @ite _ (N = 0) (Classical.propDecidable _) 0 ((q ^ p.natDegree) ^ (-(polyVal p N : ℤ)))

lemma polyPadicNorm_def (q : ℝ) (p N : k[X]) : polyPadicNorm q p N =
    @ite _ (N = 0) (Classical.propDecidable _) 0 ((q ^ p.natDegree) ^ (-(polyVal p N : ℤ))) := rfl

@[simp, grind =] theorem polyPadicNorm_zero (q : ℝ) (p : k[X]) :
    polyPadicNorm q p 0 = 0 := ite_eq_left rfl

theorem polyPadicNorm_of_ne_zero (q : ℝ) (p : k[X]) {N : k[X]} (hN : N ≠ 0) :
    polyPadicNorm q p N = (q ^ p.natDegree) ^ (-(polyVal p N : ℤ)) := ite_eq_right hN

theorem polyPadicNorm_nonneg {q : ℝ} (hq : 0 ≤ q) (p N : k[X]) : 0 ≤ polyPadicNorm q p N := by
  rcases eq_or_ne N 0 with rfl | hN <;>
    [simp; exact polyPadicNorm_of_ne_zero q p hN ▸ zpow_nonneg (pow_nonneg hq _) _]

theorem polyPadicNorm_pos {q : ℝ} (hq : 0 < q) (p : k[X]) {N : k[X]} (hN : N ≠ 0) :
    0 < polyPadicNorm q p N := polyPadicNorm_of_ne_zero q p hN ▸ zpow_pos (pow_pos hq _) _

theorem polyPadicNorm_X (q : ℝ) {N : k[X]} (hN : N ≠ 0) :
    polyPadicNorm q (Polynomial.X : k[X]) N = q ^ (-(N.natTrailingDegree : ℤ)) := by
  rw [polyPadicNorm_of_ne_zero q Polynomial.X hN, Polynomial.natDegree_X, pow_one,
    polyVal_X_eq_natTrailingDegree]

theorem infNorm_mul_polyPadicNorm_X {q : ℝ} (hq : q ≠ 0) {N : k[X]} (hN : N ≠ 0) :
    infNorm q (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) N)) *
      polyPadicNorm q (Polynomial.X : k[X]) N = q ^ ((N.natDegree : ℤ) - N.natTrailingDegree) := by
  rw [infNorm_toLaurentInf_poly q hN, polyPadicNorm_X q hN, ← zpow_natCast, ← zpow_add₀ hq,
    sub_eq_add_neg]
end PolyPadicNorm

/-! ### Function-field `p(t)`-adic Littlewood infimum and conjecture -/
section FunctionFieldLittlewood
variable {k : Type*} [Field k]
/-- The $p(t)$-adic Littlewood product $|N|_\infty \cdot |N|_{p(t)} \cdot |\{N \Theta\}|_\infty$. -/
noncomputable def padicLittlewoodProd (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) (N : k[X]) : ℝ :=
  infNorm q (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) N)) * polyPadicNorm q p N *
    infNorm q (infFracPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) N) * Θ))

lemma padicLittlewoodProd_def (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) (N : k[X]) :
    padicLittlewoodProd q p Θ N =
      infNorm q (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) N)) * polyPadicNorm q p N *
        infNorm q (infFracPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) N) * Θ)) :=
  rfl

@[simp, grind =] theorem padicLittlewoodProd_zero (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) :
    padicLittlewoodProd q p Θ 0 = 0 := by simp [padicLittlewoodProd_def]

theorem padicLittlewoodProd_nonneg {q : ℝ} (hq : 0 ≤ q) (p : k[X]) (Θ : LaurentSeries k)
    (N : k[X]) : 0 ≤ padicLittlewoodProd q p Θ N :=
  mul_nonneg (mul_nonneg (infNorm_nonneg hq _) (polyPadicNorm_nonneg hq p N)) (infNorm_nonneg hq _)

/-- The $p(t)$-adic Littlewood infimum over nonzero $N \in k[X]$. -/
noncomputable def padicLittlewoodInf (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) : ℝ :=
  sInf (Set.range (fun N : {f : k[X] // f ≠ 0} ↦ padicLittlewoodProd q p Θ N.val))

lemma padicLittlewoodInf_def (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) : padicLittlewoodInf q p Θ =
    sInf (Set.range (fun N : {f : k[X] // f ≠ 0} ↦ padicLittlewoodProd q p Θ N.val)) := rfl

/-- The $t$-adic Littlewood infimum (`p = X`). -/
noncomputable def tAdicLittlewoodInf (q : ℝ) (Θ : LaurentSeries k) : ℝ :=
  padicLittlewoodInf q Polynomial.X Θ

lemma tAdicLittlewoodInf_def (q : ℝ) (Θ : LaurentSeries k) :
    tAdicLittlewoodInf q Θ = padicLittlewoodInf q Polynomial.X Θ := rfl

/-- $\Theta \in k((T^{-1}))$ satisfies $p(t)$-LC with base $q$. -/
def SatisfiesPadicLittlewood (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) : Prop :=
  padicLittlewoodInf q p Θ = 0

lemma satisfiesPadicLittlewood_def (q : ℝ) (p : k[X]) (Θ : LaurentSeries k) :
    SatisfiesPadicLittlewood q p Θ ↔ padicLittlewoodInf q p Θ = 0 := Iff.rfl

/-- $\Theta \in k((T^{-1}))$ satisfies $t$-LC with base $q$. -/
def SatisfiesTAdicLittlewood (q : ℝ) (Θ : LaurentSeries k) : Prop :=
  SatisfiesPadicLittlewood q Polynomial.X Θ

lemma satisfiesTAdicLittlewood_def (q : ℝ) (Θ : LaurentSeries k) :
    SatisfiesTAdicLittlewood q Θ ↔ SatisfiesPadicLittlewood q Polynomial.X Θ := Iff.rfl

/-- **The Function-Field $p(t)$-adic Littlewood Conjecture** ($p(t)$-LC). -/
def FunctionFieldPadicLittlewoodConjecture : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (Θ : LaurentSeries K) (p : K[X]),
    Irreducible p → SatisfiesPadicLittlewood (Fintype.card K : ℝ) p Θ

lemma functionFieldPadicLittlewoodConjecture_def : FunctionFieldPadicLittlewoodConjecture ↔
    ∀ (K : Type) [Field K] [Fintype K] (Θ : LaurentSeries K) (p : K[X]),
      Irreducible p → SatisfiesPadicLittlewood (Fintype.card K : ℝ) p Θ := Iff.rfl

theorem padicLittlewoodInf_nonneg {q : ℝ} (hq : 0 ≤ q) (p : k[X]) (Θ : LaurentSeries k) :
    0 ≤ padicLittlewoodInf q p Θ :=
  Real.sInf_nonneg fun _ ⟨N, hN⟩ ↦ hN ▸ padicLittlewoodProd_nonneg hq p Θ N.val

theorem le_padicLittlewoodInf_iff {q : ℝ} (hq : 0 ≤ q) (p : k[X]) (Θ : LaurentSeries k) {c : ℝ} :
    c ≤ padicLittlewoodInf q p Θ ↔ ∀ N : k[X], N ≠ 0 → c ≤ padicLittlewoodProd q p Θ N := by
  let f : {f : k[X] // f ≠ 0} → ℝ := fun N ↦ padicLittlewoodProd q p Θ N.val
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, Set.forall_mem_range.mpr fun N ↦ padicLittlewoodProd_nonneg hq p Θ N.val⟩
  have hne : (Set.range f).Nonempty := ⟨f ⟨1, one_ne_zero⟩, ⟨⟨1, one_ne_zero⟩, rfl⟩⟩
  rw [padicLittlewoodInf_def]; change c ≤ sInf (Set.range f) ↔ _; rw [le_csInf_iff hbdd hne]
  exact ⟨fun h N hN ↦ h (f ⟨N, hN⟩) ⟨⟨N, hN⟩, rfl⟩, fun h _ ⟨N, hN⟩ ↦ hN ▸ h N.val N.property⟩

theorem padicLittlewoodInf_le_of_ne_zero {q : ℝ} (hq : 0 ≤ q) (p : k[X]) (Θ : LaurentSeries k)
    {N : k[X]} (hN : N ≠ 0) : padicLittlewoodInf q p Θ ≤ padicLittlewoodProd q p Θ N :=
  csInf_le ⟨0, fun _ ⟨M, hM⟩ ↦ hM ▸ padicLittlewoodProd_nonneg hq p Θ M.val⟩ ⟨⟨N, hN⟩, rfl⟩

theorem satisfiesPadicLittlewood_iff_forall_pos {q : ℝ} (hq : 0 ≤ q) (p : k[X])
    (Θ : LaurentSeries k) : SatisfiesPadicLittlewood q p Θ ↔
      ∀ ε > (0 : ℝ), ∃ N : k[X], N ≠ 0 ∧ padicLittlewoodProd q p Θ N < ε := by
  let f : {f : k[X] // f ≠ 0} → ℝ := fun N ↦ padicLittlewoodProd q p Θ N.val
  have hne : (Set.range f).Nonempty := ⟨f ⟨1, one_ne_zero⟩, ⟨⟨1, one_ne_zero⟩, rfl⟩⟩
  rw [satisfiesPadicLittlewood_def]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ le_antisymm ?_ (padicLittlewoodInf_nonneg hq p Θ)⟩
  · obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt hne (h ▸ hε); exact ⟨N.val, N.property, hN⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨N, hN, hprod⟩ := h ε hε; rw [zero_add]
    exact (padicLittlewoodInf_le_of_ne_zero hq p Θ hN).trans hprod.le

/-- Every rational function $f \in k(T)$ satisfies $p(t)$-LC for all $q \ge 0$ and $p \in k[T]$. -/
theorem satisfiesPadicLittlewood_toLaurentInf_ratFunc {q : ℝ} (hq : 0 ≤ q) (p : k[X])
    (f : RatFunc k) : SatisfiesPadicLittlewood q p (RatFunc.toLaurentInf k f) := by
  rw [satisfiesPadicLittlewood_iff_forall_pos hq]
  refine fun ε hε ↦ ⟨f.denom, RatFunc.denom_ne_zero f, ?_⟩
  have hmul : algebraMap k[X] (RatFunc k) f.denom * f = algebraMap k[X] (RatFunc k) f.num := by
    nth_rw 2 [← RatFunc.num_div_denom f]
    exact mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr
      (RatFunc.denom_ne_zero f))
  rw [padicLittlewoodProd_def, ← map_mul, hmul, infFracPart_toLaurentInf_poly, infNorm_zero,
    mul_zero]; exact hε

/-- Active positive witness over $\mathbb{F}_2$: $T^{-1}$ satisfies `p`-LC for all $p$. -/
theorem satisfiesPadicLittlewood_inv_X_zmod2 (p : (ZMod 2)[X]) :
    SatisfiesPadicLittlewood 2 p (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) := by
  simpa [RatFunc.toLaurentInf_inv_X] using satisfiesPadicLittlewood_toLaurentInf_ratFunc
    (k := ZMod 2) (by norm_num : (0 : ℝ) ≤ 2) p (RatFunc.X : RatFunc (ZMod 2))⁻¹

/-- Closed-form exponent for `padicLittlewoodProd q X Θ (X ^ e * M)`. -/
theorem tAdicLittlewoodProd_eq_zpow {q : ℝ} (hq : q ≠ 0) (Θ : LaurentSeries k) {e : ℕ} {M : k[X]}
    (hM : M.coeff 0 ≠ 0) (hR : infFracPart k (RatFunc.toLaurentInf k
      (algebraMap k[X] (RatFunc k) (Polynomial.X ^ e * M)) * Θ) ≠ 0) :
    padicLittlewoodProd q (Polynomial.X : k[X]) Θ (Polynomial.X ^ e * M) =
      q ^ ((M.natDegree : ℤ) + infDeg (infFracPart k (RatFunc.toLaurentInf k
          (algebraMap k[X] (RatFunc k) (Polynomial.X ^ e * M)) * Θ))) := by
  have hM0 : M ≠ 0 := fun h ↦ hM (by simp [h])
  have hXe := pow_ne_zero e (Polynomial.X_ne_zero : (Polynomial.X : k[X]) ≠ 0)
  rw [padicLittlewoodProd_def, infNorm_mul_polyPadicNorm_X hq (mul_ne_zero hXe hM0),
    Polynomial.natDegree_mul hXe hM0, Polynomial.natDegree_X_pow,
    Polynomial.natTrailingDegree_mul hXe hM0, Polynomial.natTrailingDegree_X_pow,
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hM), add_zero, infNorm_of_ne_zero q hR,
    ← zpow_add₀ hq]; congr 1; omega

/-- Lower-bound criterion for `tAdicLittlewoodInf`. -/
theorem le_tAdicLittlewoodInf_of_forall_infDeg {q : ℝ} (hq : 1 < q) (Θ : LaurentSeries k) (L : ℤ)
    (h : ∀ (e : ℕ) (M : k[X]), M.coeff 0 ≠ 0 →
      let R := infFracPart k
        (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (Polynomial.X ^ e * M)) * Θ)
      R ≠ 0 ∧ -((M.natDegree : ℤ) + L) ≤ infDeg R) : q ^ (-L) ≤ tAdicLittlewoodInf q Θ := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  rw [tAdicLittlewoodInf_def, le_padicLittlewoodInf_iff hq0.le]; intro N hN
  obtain ⟨M, hM, hNeq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hN
  obtain ⟨hR, hdeg⟩ := h N.natTrailingDegree M hM
  rw [hNeq, tAdicLittlewoodProd_eq_zpow hq0.ne' Θ hM hR, zpow_le_zpow_iff_right₀ hq]; omega
end FunctionFieldLittlewood

/-! ### Field-extension invariance of `tAdicLittlewoodInf` -/
section BaseChange
/-- Coefficientwise base change of a Laurent series along `φ : k →+* K`. -/
noncomputable def mapLaurent {k K : Type*} [CommSemiring k] [CommSemiring K] (φ : k →+* K) :
    LaurentSeries k →+* LaurentSeries K := HahnSeries.mapRingHom φ

lemma mapLaurent_def {k K : Type*} [CommSemiring k] [CommSemiring K] (φ : k →+* K) :
    mapLaurent φ = HahnSeries.mapRingHom φ := rfl

@[simp, grind =] theorem coeff_mapLaurent {k K : Type*} [CommSemiring k] [CommSemiring K]
    (φ : k →+* K) (Θ : LaurentSeries k) (n : ℤ) :
    (mapLaurent φ Θ).coeff n = φ (Θ.coeff n) := HahnSeries.coeff_mapRingHom φ Θ n

theorem mapLaurent_eq_zero_iff {k K : Type*} [Field k] [Field K] (φ : k →+* K)
    {Θ : LaurentSeries k} : mapLaurent φ Θ = 0 ↔ Θ = 0 :=
  map_eq_zero_iff (mapLaurent φ) (HahnSeries.mapRingHom_injective φ.injective)

theorem infDeg_mapLaurent {k K : Type*} [Field k] [Field K] (φ : k →+* K) (Θ : LaurentSeries k) :
    infDeg (mapLaurent φ Θ) = infDeg Θ := by
  rw [infDeg_def, infDeg_def, mapLaurent_def, HahnSeries.mapRingHom_apply,
    HahnSeries.order_map_of_injective _ φ.injective]

theorem infNorm_mapLaurent {k K : Type*} [Field k] [Field K] (φ : k →+* K) (q : ℝ)
    (Θ : LaurentSeries k) : infNorm q (mapLaurent φ Θ) = infNorm q Θ := by
  rcases eq_or_ne Θ 0 with rfl | hΘ; · simp
  rw [infNorm_of_ne_zero q (mt (mapLaurent_eq_zero_iff φ).mp hΘ), infNorm_of_ne_zero q hΘ,
    infDeg_mapLaurent]

theorem mapLaurent_toLaurentInf_poly {k K : Type*} [Field k] [Field K] (φ : k →+* K) (N : k[X]) :
    mapLaurent φ (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) N)) =
      RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (N.map φ)) := by
  ext n; rw [coeff_mapLaurent, RatFunc.coeff_toLaurentInf_poly, RatFunc.coeff_toLaurentInf_poly]
  split_ifs with hn <;> [exact (Polynomial.coeff_map φ _).symm; exact map_zero φ]

theorem infFracPart_mapLaurent {k K : Type*} [CommSemiring k] [CommSemiring K] (φ : k →+* K)
    (Θ : LaurentSeries k) : infFracPart K (mapLaurent φ Θ) = mapLaurent φ (infFracPart k Θ) := by
  ext n; rw [coeff_infFracPart, coeff_mapLaurent, coeff_mapLaurent, coeff_infFracPart]
  split_ifs with hn <;> [rfl; exact (map_zero φ).symm]

private lemma natTrailingDegree_map_eq {k K : Type*} [Field k] [Field K] (φ : k →+* K) (N : k[X]) :
    (N.map φ).natTrailingDegree = N.natTrailingDegree := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
    (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
  · simpa [Polynomial.coeff_map, map_eq_zero_iff φ φ.injective] using
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr hN
  · have hnz := Polynomial.coeff_natTrailingDegree_ne_zero.mpr
      ((Polynomial.map_ne_zero hN) : N.map φ ≠ 0)
    rwa [Polynomial.coeff_map, ne_eq, map_eq_zero_iff φ φ.injective] at hnz

private lemma coeff_toInf_mul {k : Type*} [Field k] (N : k[X]) (Θ : LaurentSeries k)
    {M : ℕ} (hM : N.natDegree < M) (n : ℤ) :
    (toInf k N * Θ).coeff n = ∑ i ∈ Finset.range M, N.coeff i * Θ.coeff (n + i) := by
  have hN : toInf k N = ∑ i ∈ Finset.range M, HahnSeries.single (-(i : ℤ)) (N.coeff i) := by
    ext m; rw [toInf_apply, RatFunc.coeff_toLaurentInf_poly, HahnSeries.coeff_sum]
    simp_rw [HahnSeries.coeff_single]; by_cases hm : m ≤ 0
    · rw [ite_eq_left hm]; symm; by_cases hlt : (-m).toNat < M
      · rw [Finset.sum_eq_single (-m).toNat, ite_eq_left (by omega)]
        · exact fun _ _ hi ↦ ite_eq_right (by omega)
        · exact fun h ↦ absurd (Finset.mem_range.mpr hlt) h
      · rw [Finset.sum_eq_zero]; · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        exact fun _ hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)
    · rw [ite_eq_right hm]; exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)).symm
  rw [hN, Finset.sum_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [HahnSeries.coeff_single_mul, sub_neg_eq_add]

/-- **Base-change invariance of $t$-LC**: `tAdicLittlewoodInf q (mapLaurent φ Θ) =
tAdicLittlewoodInf q Θ` for any field homomorphism `φ : k →+* K` and `1 < q`. -/
theorem tAdicLittlewoodInf_map_eq {k K : Type*} [Field k] [Field K] (φ : k →+* K) {q : ℝ}
    (hq : 1 < q) (Θ : LaurentSeries k) :
    tAdicLittlewoodInf q (mapLaurent φ Θ) = tAdicLittlewoodInf q Θ := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le; refine le_antisymm ?_ ?_
  · rw [tAdicLittlewoodInf_def, tAdicLittlewoodInf_def, le_padicLittlewoodInf_iff hq0]
    intro N hN; have hN' : N.map φ ≠ 0 := Polynomial.map_ne_zero hN
    refine (padicLittlewoodInf_le_of_ne_zero hq0 _ _ hN').trans_eq ?_
    rw [padicLittlewoodProd_def, padicLittlewoodProd_def, infNorm_toLaurentInf_poly q hN',
      infNorm_toLaurentInf_poly q hN, Polynomial.natDegree_map_eq_of_injective φ.injective,
      polyPadicNorm_X q hN', polyPadicNorm_X q hN, natTrailingDegree_map_eq,
      ← mapLaurent_toLaurentInf_poly, ← map_mul, infFracPart_mapLaurent, infNorm_mapLaurent]
  · rw [tAdicLittlewoodInf_def, tAdicLittlewoodInf_def, le_padicLittlewoodInf_iff hq0]
    intro N hN; let _ : Algebra k K := φ.toAlgebra
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k
      (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hN)
    let N' : k[X] := ∑ i ∈ Finset.range (N.natDegree + 1), Polynomial.monomial i (ψ (N.coeff i))
    have hcoeff' (i : ℕ) : N'.coeff i = ψ (N.coeff i) := by
      dsimp only [N']; rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hi : i < N.natDegree + 1
      · rw [Finset.sum_eq_single i (fun _ _ hj ↦ ite_eq_right hj.symm)
          (fun h ↦ absurd (Finset.mem_range.mpr hi) h), ite_eq_left rfl]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero,
          Finset.sum_eq_zero fun _ hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)]
    have hN'0 : N' ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hc := congrArg (fun P : k[X] ↦ P.coeff N.natTrailingDegree) h0
      rwa [hcoeff', Polynomial.coeff_zero, hψ] at hc
    have hdeg' : N'.natDegree ≤ N.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun m hm ↦ by rw [hcoeff', Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
    have htrail' : N.natTrailingDegree ≤ N'.natTrailingDegree := by_contra fun hlt ↦
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr hN'0 <| by
        rw [hcoeff', Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hlt),
          map_zero]
    have hfrac_coeff (n : ℤ) : (infFracPart k (toInf k N' * Θ)).coeff n =
        ψ ((infFracPart K (toInf K N * mapLaurent φ Θ)).coeff n) := by
      rw [coeff_infFracPart, coeff_infFracPart]; split_ifs with hn
      · rw [coeff_toInf_mul N' Θ (Nat.lt_succ_of_le hdeg'),
          coeff_toInf_mul N (mapLaurent φ Θ) (Nat.lt_succ_self _), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcoeff', coeff_mapLaurent,
          show N.coeff i * φ (Θ.coeff (n + i)) = Θ.coeff (n + i) • N.coeff i from by
            rw [Algebra.smul_def, mul_comm]; rfl, ψ.map_smul, smul_eq_mul, mul_comm]
      · exact (map_zero ψ).symm
    have hinf3 : infNorm q (infFracPart k (toInf k N' * Θ)) ≤
        infNorm q (infFracPart K (toInf K N * mapLaurent φ Θ)) := by
      set R := infFracPart K (toInf K N * mapLaurent φ Θ); rcases eq_or_ne R 0 with hR | hR
      · have hR' : infFracPart k (toInf k N' * Θ) = 0 := by ext n; simp [hfrac_coeff n, hR]
        simp [hR, hR']
      · rw [infNorm_of_ne_zero q hR, infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
        exact fun n hn ↦ by
          rw [hfrac_coeff n, (infDeg_le_iff_forall_coeff_eq_zero hR).mp le_rfl n hn, map_zero]
    refine (padicLittlewoodInf_le_of_ne_zero hq0 _ _ hN'0).trans (mul_le_mul (mul_le_mul ?_ ?_
      (polyPadicNorm_nonneg hq0 _ _) (infNorm_nonneg hq0 _)) hinf3 (infNorm_nonneg hq0 _)
      (mul_nonneg (infNorm_nonneg hq0 _) (polyPadicNorm_nonneg hq0 _ _)))
    · rw [infNorm_toLaurentInf_poly q hN'0, infNorm_toLaurentInf_poly q hN]
      exact pow_le_pow_right₀ hq.le hdeg'
    · rw [polyPadicNorm_X q hN'0, polyPadicNorm_X q hN, zpow_le_zpow_iff_right₀ hq]; omega

/-- Field-extension invariance of `SatisfiesTAdicLittlewood` for `1 < q`. -/
theorem satisfiesTAdicLittlewood_map_iff {k K : Type*} [Field k] [Field K] (φ : k →+* K)
    {q : ℝ} (hq : 1 < q) (Θ : LaurentSeries k) :
    SatisfiesTAdicLittlewood q (mapLaurent φ Θ) ↔ SatisfiesTAdicLittlewood q Θ := by
  rw [satisfiesTAdicLittlewood_def, satisfiesTAdicLittlewood_def, satisfiesPadicLittlewood_def,
    satisfiesPadicLittlewood_def, ← tAdicLittlewoodInf_def, ← tAdicLittlewoodInf_def,
    tAdicLittlewoodInf_map_eq φ hq]
end BaseChange

/-! ### Laurent substitution `substInv` and Robertson's Substitution Theorem -/
section Substitution
variable {k : Type*} [Field k]
/-- Substitution $\Theta(p(T)) := \sum_{i \ge 1} \Theta_i p(T)^{-i} \in k((T^{-1}))$. -/
noncomputable def substInv (p : k[X]) (Θ : LaurentSeries k) : LaurentSeries k :=
  PowerSeries.heval (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p))⁻¹
    (toPowerSeriesLinearMap k (infFracPart k Θ))

lemma substInv_def (p : k[X]) (Θ : LaurentSeries k) : substInv p Θ =
    PowerSeries.heval (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p))⁻¹
      (toPowerSeriesLinearMap k (infFracPart k Θ)) := rfl

@[simp, grind =] theorem substInv_zero (p : k[X]) : substInv p (0 : LaurentSeries k) = 0 := by
  rw [substInv_def, map_zero, map_zero, map_zero]

theorem substInv_add (p : k[X]) (Θ₁ Θ₂ : LaurentSeries k) :
    substInv p (Θ₁ + Θ₂) = substInv p Θ₁ + substInv p Θ₂ := by
  rw [substInv_def, map_add, map_add, map_add, substInv_def, substInv_def]

theorem substInv_smul (p : k[X]) (c : k) (Θ : LaurentSeries k) :
    substInv p (c • Θ) = c • substInv p Θ := by
  rw [substInv_def, map_smul, map_smul, map_smul, substInv_def]

@[simp, grind =] theorem substInv_infFracPart (p : k[X]) (Θ : LaurentSeries k) :
    substInv p (infFracPart k Θ) = substInv p Θ := by
  rw [substInv_def, infFracPart_infFracPart, substInv_def]

private lemma toInf_ne_zero {p : k[X]} (hp : 0 < p.natDegree) : toInf k p ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective k)).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr
      (Polynomial.ne_zero_of_natDegree_gt hp))

private lemma inv_toInf_orderTop_pos {p : k[X]} (hp : 0 < p.natDegree) :
    (0 : WithTop ℤ) < (toInf k p)⁻¹.orderTop := by
  have hord : (toInf k p)⁻¹.order = p.natDegree := by
    have h := infDeg_inv (toInf k p)
    have hp_deg : (toInf k p).infDeg = p.natDegree := by rw [toInf_apply, infDeg_toLaurentInf_poly]
    rw [hp_deg, infDeg_def] at h; omega
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero (toInf_ne_zero hp)), hord]
  exact WithTop.coe_pos.mpr (Int.natCast_pos.mpr hp)

private lemma coeff_heval_of_lt {x : LaurentSeries k} (hx : (0 : WithTop ℤ) < x.orderTop)
    (f : PowerSeries k) {n : ℤ} (hn : n < 0) : (PowerSeries.heval x f).coeff n = 0 := by
  rw [PowerSeries.coeff_heval]; refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
  simp only [HahnSeries.SummableFamily.coeff_apply, HahnSeries.SummableFamily.smulFamily_toFun,
    HahnSeries.SummableFamily.powers_of_orderTop_pos hx, HahnSeries.coeff_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ (HahnSeries.coeff_eq_zero_of_lt_orderTop ?_)
  rcases m with _ | m; · simp [hn]
  exact lt_of_lt_of_le (WithTop.coe_lt_zero.mpr hn)
    (le_trans (nsmul_nonneg hx.le (m + 1)) HahnSeries.orderTop_nsmul_le_orderTop_pow)

theorem coeff_substInv_of_le_zero {p : k[X]} (hp : 0 < p.natDegree) (Θ : LaurentSeries k)
    {n : ℤ} (hn : n ≤ 0) : (substInv p Θ).coeff n = 0 := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact coeff_heval_of_lt (inv_toInf_orderTop_pos hp) _ hlt
  · rw [substInv_def, PowerSeries.coeff_heval_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeriesLinearMap,
      Nat.cast_zero, coeff_infFracPart, ite_eq_right (by omega)]

/-- For nonconstant `p` and nonzero strictly fractional `R`, `substInv p R` is nonzero with
$\deg_\infty(\mathrm{substInv}_p(R)) = (\deg p) \cdot \deg_\infty(R)$. -/
theorem infDeg_substInv {p : k[X]} (hp : 0 < p.natDegree) {R : LaurentSeries k}
    (hR_frac : ∀ n ≤ 0, R.coeff n = 0) (hR : R ≠ 0) :
    substInv p R ≠ 0 ∧ infDeg (substInv p R) = (p.natDegree : ℤ) * infDeg R := by
  have hx := inv_ne_zero (toInf_ne_zero hp); have hx_pos := inv_toInf_orderTop_pos hp
  have hord_pos : 0 < R.order := by_contra fun hle ↦ hR <| by
    have h0 := hR_frac R.order (not_lt.mp hle); rwa [← infSgn_def, infSgn_eq_zero_iff] at h0
  let r : ℕ := R.order.toNat; have hr_coe : (r : ℤ) = R.order := Int.toNat_of_nonneg hord_pos.le
  let f : PowerSeries k := toPowerSeriesLinearMap k (infFracPart k R)
  have hf_frac : infFracPart k R = R := by
    ext n; rw [coeff_infFracPart]; split_ifs with hn <;> [rfl; exact (hR_frac n (by omega)).symm]
  let g : PowerSeries k := PowerSeries.mk fun j ↦ f.coeff (r + 1 + j)
  have hf_eq : f = PowerSeries.C (R.coeff R.order) * PowerSeries.X ^ r +
      PowerSeries.X ^ (r + 1) * g := by
    ext m; rw [map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow_mul']
    by_cases hm : m < r
    · rw [ite_eq_right hm.ne, ite_eq_right (Nat.not_le.mpr (by omega)), add_zero,
        coeff_toPowerSeriesLinearMap, hf_frac]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [← hr_coe]; exact_mod_cast hm)
    · by_cases hmr : m = r
      · subst hmr; rw [ite_eq_left rfl, ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self r)),
          add_zero, coeff_toPowerSeriesLinearMap, hf_frac, hr_coe]
      · have hle := Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hm) (Ne.symm hmr))
        rw [ite_eq_right hmr, ite_eq_left hle, zero_add, PowerSeries.coeff_mk,
          add_tsub_cancel_of_le hle]
  set x := (toInf k p)⁻¹; have hx_deg : infDeg x = -(p.natDegree : ℤ) := by
    rw [infDeg_inv, toInf_apply, infDeg_toLaurentInf_poly]
  let lead : LaurentSeries k := HahnSeries.C (R.coeff R.order) * x ^ r
  let tail : LaurentSeries k := x ^ (r + 1) * PowerSeries.heval x g
  have hsub_eq : substInv p R = lead + tail := by
    have hsmul : R.coeff R.order • (1 : LaurentSeries k) = HahnSeries.C (R.coeff R.order) := by
      rw [HahnSeries.C_apply, ← mul_one (HahnSeries.single 0 _), HahnSeries.single_zero_mul_eq_smul]
    rw [substInv_def]; change PowerSeries.heval x f = lead + tail
    rw [hf_eq, map_add, map_mul, map_mul, map_pow, map_pow, PowerSeries.heval_X x hx_pos,
      PowerSeries.heval_C x, hsmul]
  have hC_ne : (HahnSeries.C (R.coeff R.order) : LaurentSeries k) ≠ 0 := by
    rw [HahnSeries.C_apply]
    exact HahnSeries.single_ne_zero (by rwa [← infSgn_def, infSgn_ne_zero_iff])
  have hlead_ne : lead ≠ 0 := mul_ne_zero hC_ne (pow_ne_zero r hx)
  have hlead_deg : infDeg lead = (p.natDegree : ℤ) * infDeg R := by
    rw [infDeg_mul hC_ne (pow_ne_zero r hx), infDeg_C, zero_add, infDeg_pow hx r, hx_deg,
      infDeg_def, ← hr_coe]; ring
  rw [hsub_eq]; rcases eq_or_ne tail 0 with htail | htail
  · rw [htail, add_zero]; exact ⟨hlead_ne, hlead_deg⟩
  have hg_ne : PowerSeries.heval x g ≠ 0 := fun h0 ↦ htail (by simp [tail, h0])
  have hg_ord : 0 ≤ (PowerSeries.heval x g).order := by_contra fun hlt ↦ hg_ne <| by
    have h0 := coeff_heval_of_lt hx_pos g (not_le.mp hlt)
    rwa [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at h0
  have hlt : infDeg tail < infDeg lead := by
    have hr_pos : (0 : ℤ) < r := hr_coe ▸ hord_pos
    have hp_pos : (0 : ℤ) < p.natDegree := Int.natCast_pos.mpr hp
    rw [show tail = x ^ (r + 1) * PowerSeries.heval x g from rfl,
      infDeg_mul (pow_ne_zero (r + 1) hx) hg_ne, infDeg_pow hx (r + 1), hx_deg, hlead_deg,
      infDeg_def, infDeg_def, ← hr_coe, Nat.cast_add, Nat.cast_one]; nlinarith
  exact ⟨add_ne_zero_of_infDeg_lt hlt, (infDeg_add_eq_left hlead_ne htail hlt).trans hlead_deg⟩

private lemma toInf_X_mul_substInv {p : k[X]} (hp : 0 < p.natDegree) (Θ : LaurentSeries k) :
    toInf k p * substInv p Θ = toInf k (Polynomial.C (Θ.coeff 1)) +
      substInv p (infFracPart k (toInf k Polynomial.X * Θ)) := by
  let R₁ := infFracPart k (toInf k Polynomial.X * Θ)
  have hf_eq : toPowerSeriesLinearMap k (infFracPart k Θ) =
      PowerSeries.X * (PowerSeries.C (Θ.coeff 1) + toPowerSeriesLinearMap k R₁) := by
    ext m; rw [coeff_toPowerSeriesLinearMap, coeff_infFracPart]; rcases m with _ | m
    · rw [ite_eq_right (by omega), PowerSeries.coeff_zero_X_mul]
    · rw [ite_eq_left (by omega), PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C]
      rcases m with _ | m <;>
        simp [coeff_toPowerSeriesLinearMap, R₁, toInf_apply, HahnSeries.coeff_single_mul]
  have heval_eq := congrArg (PowerSeries.heval (toInf k p)⁻¹) hf_eq
  rw [map_mul, map_add, PowerSeries.heval_X _ (inv_toInf_orderTop_pos hp),
    PowerSeries.heval_C _] at heval_eq
  have hC1 : Θ.coeff 1 • (1 : LaurentSeries k) = toInf k (Polynomial.C (Θ.coeff 1)) := by
    rw [toInf_apply, RatFunc.algebraMap_C, RatFunc.toLaurentInf_C, HahnSeries.C_apply,
      ← mul_one (HahnSeries.single 0 _), HahnSeries.single_zero_mul_eq_smul]
  have hmul := congrArg (toInf k p * ·) heval_eq
  rw [← mul_assoc, mul_inv_cancel₀ (toInf_ne_zero hp), one_mul, hC1] at hmul
  simpa only [substInv_def, toInf_apply, infFracPart_infFracPart, R₁] using hmul

private lemma toInf_X_pow_mul_substInv {p : k[X]} (hp : 0 < p.natDegree) (d : ℕ)
    {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) :
    toInf k (p ^ d) * substInv p Θ =
      toInf k ((infPolyPart k (toInf k (Polynomial.X ^ d) * Θ)).comp p) +
        substInv p (infFracPart k (toInf k (Polynomial.X ^ d) * Θ)) := by
  induction d with
  | zero =>
    have hs := infPolyPart_eq_and_infFracPart_eq_of_eq_add
      (w := toInf k 1 * Θ) (a := 0) (r := Θ) (by simp) hΘ
    rw [pow_zero, pow_zero, hs.1, hs.2, Polynomial.zero_comp, map_zero, map_one, one_mul, zero_add]
  | succ d ih =>
    let Q := infPolyPart k (toInf k (Polynomial.X ^ d) * Θ)
    let R := infFracPart k (toInf k (Polynomial.X ^ d) * Θ)
    have hQ1 : infPolyPart k (toInf k Polynomial.X * R) = Polynomial.C (R.coeff 1) := by
      ext j; rw [coeff_infPolyPart, toInf_apply, RatFunc.algebraMap_X, RatFunc.toLaurentInf_X,
        HahnSeries.coeff_single_mul, sub_neg_eq_add, Polynomial.coeff_C]
      rcases j with _ | j; · simp
      rw [ite_eq_right (Nat.succ_ne_zero j), one_mul, coeff_infFracPart, ite_eq_right (by omega)]
    have hXR : toInf k Polynomial.X * R =
        toInf k (Polynomial.C (R.coeff 1)) + infFracPart k (toInf k Polynomial.X * R) :=
      hQ1 ▸ (toLaurentInf_infPolyPart_add_infFracPart _).symm
    have hnext : toInf k (Polynomial.X ^ (d + 1)) * Θ =
        toInf k (Polynomial.X * Q + Polynomial.C (R.coeff 1)) +
          infFracPart k (toInf k Polynomial.X * R) := by
      conv_lhs => rw [pow_succ', map_mul, mul_assoc,
        (toLaurentInf_infPolyPart_add_infFracPart (toInf k (Polynomial.X ^ d) * Θ)).symm,
        mul_add, hXR, ← add_assoc, ← toInf_apply, ← map_mul, ← map_add]
    have hsplit := infPolyPart_eq_and_infFracPart_eq_of_eq_add hnext fun n hn ↦ by
      rw [coeff_infFracPart, ite_eq_right (by omega)]
    rw [hsplit.1, hsplit.2, pow_succ', map_mul, mul_assoc, ih, mul_add, toInf_X_mul_substInv hp R,
      ← add_assoc, ← map_mul, ← map_add, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.C_comp]

/-- **Polynomial-substitution equivariance**:
$M(p)\Theta(p) = [M\Theta](p) + \mathrm{substInv}_p\{M\Theta\}$. -/
theorem toLaurentInf_comp_mul_substInv {p : k[X]} (hp : 0 < p.natDegree) {Θ : LaurentSeries k}
    (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) (M : k[X]) :
    RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (M.comp p)) * substInv p Θ =
      RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k)
        ((infPolyPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) M) * Θ)).comp p)) +
      substInv p (infFracPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) M) * Θ)) := by
  change toInf k (M.comp p) * substInv p Θ =
    toInf k ((infPolyPart k (toInf k M * Θ)).comp p) + substInv p (infFracPart k (toInf k M * Θ))
  induction M using Polynomial.induction_on' with
  | add A B hA hB =>
    simp only [Polynomial.add_comp, map_add, add_mul, hA, hB, substInv_add]; abel
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hsm (W : LaurentSeries k) : toInf k (Polynomial.C c) * W = c • W := by
      rw [toInf_apply, RatFunc.algebraMap_C, RatFunc.toLaurentInf_C, HahnSeries.C_apply,
        HahnSeries.single_zero_mul_eq_smul]
    have hc : toInf k (Polynomial.C c * Polynomial.X ^ d) * Θ =
        c • (toInf k (Polynomial.X ^ d) * Θ) := by rw [map_mul, mul_assoc, hsm]
    rw [hc, map_smul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, substInv_smul,
      map_mul, mul_assoc, toInf_X_pow_mul_substInv hp d hΘ, mul_add, ← map_mul, hsm]

theorem infFracPart_toLaurentInf_comp_mul_substInv {p : k[X]} (hp : 0 < p.natDegree)
    {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) (M : k[X]) :
    infFracPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) (M.comp p)) *
        substInv p Θ) =
      substInv p (infFracPart k (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) M) * Θ)) :=
  (infPolyPart_eq_and_infFracPart_eq_of_eq_add (toLaurentInf_comp_mul_substInv hp hΘ M)
    fun _ hn ↦ coeff_substInv_of_le_zero hp _ hn).2

private lemma sum_ne_zero_and_deg_le {α D ι : Type*} [AddCommGroup α] [LinearOrder D] (deg : α → D)
    (hlt_add : ∀ x y : α, x ≠ 0 → y ≠ 0 → deg y < deg x → x + y ≠ 0 ∧ deg (x + y) = deg x)
    (s : Finset ι) (T : ι → α)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, T a ≠ 0 → T b ≠ 0 → a ≠ b → deg (T a) ≠ deg (T b))
    {a : ι} (ha : a ∈ s) (ha0 : T a ≠ 0) : ∑ x ∈ s, T x ≠ 0 ∧ deg (T a) ≤ deg (∑ x ∈ s, T x) := by
  classical
  suffices ∀ s : Finset ι,
      (∀ u ∈ s, ∀ v ∈ s, T u ≠ 0 → T v ≠ 0 → u ≠ v → deg (T u) ≠ deg (T v)) →
      (∃ z ∈ s, T z ≠ 0) → ∑ x ∈ s, T x ≠ 0 ∧ (∃ y ∈ s, T y ≠ 0 ∧ deg (∑ x ∈ s, T x) = deg (T y)) ∧
        ∀ u ∈ s, T u ≠ 0 → deg (T u) ≤ deg (∑ x ∈ s, T x) by
    have h := this s hinj ⟨a, ha, ha0⟩; exact ⟨h.1, h.2.2 a ha ha0⟩
  intro s; induction s using Finset.induction with
  | empty => rintro _ ⟨_, h, _⟩; exact absurd h (Finset.notMem_empty _)
  | insert x s hx ih =>
    rintro hinj ⟨z, hz, hz0⟩; rw [Finset.sum_insert hx]
    by_cases hS : ∃ w ∈ s, T w ≠ 0
    · obtain ⟨hS0, ⟨y₀, hy₀, hy₀0, hSdeg⟩, hSle⟩ := ih (fun u hu v hv ↦
        hinj u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)) hS
      by_cases hx0 : T x = 0
      · exact ⟨by simpa [hx0], ⟨y₀, Finset.mem_insert_of_mem hy₀, hy₀0, by simpa [hx0]⟩,
          fun u hu hu0 ↦ by rcases Finset.mem_insert.mp hu with rfl | hus; · exact absurd hx0 hu0
                            simpa [hx0] using hSle u hus hu0⟩
      · rcases lt_or_gt_of_ne (hSdeg ▸ hinj x (Finset.mem_insert_self x s) y₀
          (Finset.mem_insert_of_mem hy₀) hx0 hy₀0 fun h ↦ hx (h ▸ hy₀)) with hlt | hgt
        · obtain ⟨hne', hdeg⟩ := hlt_add _ _ hS0 hx0 hlt; rw [add_comm] at hne' hdeg
          exact ⟨hne', ⟨y₀, Finset.mem_insert_of_mem hy₀, hy₀0, hdeg.trans hSdeg⟩, fun u hu hu0 ↦ by
            rw [hdeg]; exact (Finset.mem_insert.mp hu).elim (· ▸ hlt.le) (hSle u · hu0)⟩
        · obtain ⟨hne', hdeg⟩ := hlt_add _ _ hx0 hS0 hgt
          exact ⟨hne', ⟨x, Finset.mem_insert_self x s, hx0, hdeg⟩, fun u hu hu0 ↦ by
            rw [hdeg]; exact (Finset.mem_insert.mp hu).elim (· ▸ le_rfl) fun hus ↦
              (hSle u hus hu0).trans hgt.le⟩
    · push Not at hS; rw [Finset.sum_eq_zero hS, add_zero]
      have hx0 : T x ≠ 0 := (Finset.mem_insert.mp hz).elim (· ▸ hz0) fun hzs ↦ absurd (hS z hzs) hz0
      exact ⟨hx0, ⟨x, Finset.mem_insert_self x s, hx0, rfl⟩, fun u hu hu0 ↦
        (Finset.mem_insert.mp hu).elim (· ▸ le_rfl) fun hus ↦ absurd (hS u hus) hu0⟩

/-- Every polynomial `N : k[X]` admits a base-`p` decomposition
$N = \sum_{j < \deg p} X^j N_j(p)$ for nonconstant `p : k[X]`. -/
theorem exists_basePDecomp {p : k[X]} (hp : 0 < p.natDegree) (N : k[X]) :
    ∃ f : Fin p.natDegree → k[X],
      N = ∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (f j).comp p := by
  classical
  suffices ∀ n : ℕ, ∀ N : k[X], N.natDegree ≤ n → ∃ f : Fin p.natDegree → k[X],
      N = ∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (f j).comp p from this N.natDegree N le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hNn; rcases eq_or_ne N 0 with rfl | hN; · exact ⟨fun _ ↦ 0, by simp⟩
    have hmod : N % p = ∑ j : Fin p.natDegree,
        Polynomial.X ^ j.val * (Polynomial.C ((N % p).coeff j.val)).comp p := by
      conv_lhs => rw [Polynomial.as_sum_range' (N % p) p.natDegree
        (Polynomial.natDegree_mod_lt N hp.ne')]
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.C_comp, ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    by_cases hdiv0 : N / p = 0
    · refine ⟨fun j ↦ Polynomial.C ((N % p).coeff j.val), ?_⟩
      have hNp := (EuclideanDomain.div_add_mod N p).symm
      rwa [hdiv0, mul_zero, zero_add, hmod] at hNp
    · have hd := Polynomial.degree_div_lt hN (Polynomial.natDegree_pos_iff_degree_pos.mp hp)
      rw [Polynomial.degree_eq_natDegree hdiv0, Polynomial.degree_eq_natDegree hN,
        Nat.cast_lt] at hd
      obtain ⟨g, hg⟩ := ih (N / p).natDegree (hd.trans_le hNn) (N / p) le_rfl
      refine ⟨fun j ↦ Polynomial.C ((N % p).coeff j.val) + Polynomial.X * g j, ?_⟩
      calc N = p * (N / p) + N % p := (EuclideanDomain.div_add_mod N p).symm
        _ = p * (∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (g j).comp p) +
              ∑ j : Fin p.natDegree, Polynomial.X ^ j.val *
                (Polynomial.C ((N % p).coeff j.val)).comp p := by conv_lhs => rw [hg, hmod]
        _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, mul_add]; ring

private lemma comp_ne_zero_of_natDegree_pos {p f : k[X]} (hp : 0 < p.natDegree) (hf : f ≠ 0) :
    f.comp p ≠ 0 := fun h ↦ by
  rcases Polynomial.comp_eq_zero_iff.mp h with rfl | ⟨_, hpC⟩
  · exact hf rfl
  · rw [hpC, Polynomial.natDegree_C] at hp; exact lt_irrefl 0 hp

private lemma basePDecomp_inj {p : k[X]} (hp : 0 < p.natDegree) (f : Fin p.natDegree → k[X]) :
    ∀ a ∈ (Finset.univ : Finset (Fin p.natDegree)), ∀ b ∈ (Finset.univ : Finset (Fin p.natDegree)),
      Polynomial.X ^ a.val * (f a).comp p ≠ 0 → Polynomial.X ^ b.val * (f b).comp p ≠ 0 →
      a ≠ b → (Polynomial.X ^ a.val * (f a).comp p).natDegree ≠
        (Polynomial.X ^ b.val * (f b).comp p).natDegree := by
  intro a _ b _ ha0 hb0 hab heq
  have hdeg (c : Fin p.natDegree) (hc : f c ≠ 0) :
      (Polynomial.X ^ c.val * (f c).comp p).natDegree = c.val + p.natDegree * (f c).natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero c.val Polynomial.X_ne_zero)
        (comp_ne_zero_of_natDegree_pos hp hc), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_comp, mul_comm]
  rw [hdeg a fun h ↦ ha0 (by simp [h]), hdeg b fun h ↦ hb0 (by simp [h])] at heq
  have hmod := congrArg (· % p.natDegree) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt] at hmod
  exact hab (Fin.ext hmod)

private lemma basePDecomp_sum_ne_zero_and_deg_le {p : k[X]} (hp : 0 < p.natDegree)
    (f : Fin p.natDegree → k[X]) {j : Fin p.natDegree} (hj : f j ≠ 0) :
    ∑ i : Fin p.natDegree, Polynomial.X ^ i.val * (f i).comp p ≠ 0 ∧
      j.val + p.natDegree * (f j).natDegree ≤
        (∑ i : Fin p.natDegree, Polynomial.X ^ i.val * (f i).comp p).natDegree := by
  have hj0 := mul_ne_zero (pow_ne_zero j.val Polynomial.X_ne_zero)
    (comp_ne_zero_of_natDegree_pos hp hj)
  have hlt_add (x y : k[X]) (_ : x ≠ 0) (_ : y ≠ 0) (hlt : y.natDegree < x.natDegree) :
      x + y ≠ 0 ∧ (x + y).natDegree = x.natDegree :=
    ⟨fun h0 ↦ by rw [eq_neg_of_add_eq_zero_left h0, Polynomial.natDegree_neg] at hlt; omega,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt⟩
  obtain ⟨hne, hle⟩ := sum_ne_zero_and_deg_le (α := k[X]) (D := ℕ) Polynomial.natDegree hlt_add
    Finset.univ (fun i : Fin p.natDegree ↦ Polynomial.X ^ i.val * (f i).comp p)
    (basePDecomp_inj hp f) (Finset.mem_univ j) hj0
  have hdeg : (Polynomial.X ^ j.val * (f j).comp p).natDegree =
      j.val + p.natDegree * (f j).natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero j.val Polynomial.X_ne_zero)
      (comp_ne_zero_of_natDegree_pos hp hj), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_comp, Nat.mul_comm]
  exact ⟨hne, hdeg ▸ hle⟩

/-- Uniqueness of the base-`p` polynomial decomposition. -/
theorem eq_of_sum_X_pow_mul_comp_eq {p : k[X]} (hp : 0 < p.natDegree)
    {f g : Fin p.natDegree → k[X]}
    (h : ∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (f j).comp p =
         ∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (g j).comp p) : f = g := by
  ext1 j; by_contra hne
  have h0 : ∑ i : Fin p.natDegree, Polynomial.X ^ i.val * (f i - g i).comp p = 0 := by
    simp_rw [Polynomial.sub_comp, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  exact (basePDecomp_sum_ne_zero_and_deg_le hp (fun i ↦ f i - g i) (sub_ne_zero.mpr hne)).1 h0

private lemma basePDecomp_natDegree_and_polyVal {p N : k[X]} (hp : 0 < p.natDegree)
    {f : Fin p.natDegree →
        k[X]} (hN : N = ∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (f j).comp p)
    {j : Fin p.natDegree} (hj : f j ≠ 0) :
    j.val + p.natDegree * (f j).natDegree ≤ N.natDegree ∧
      polyVal p N ≤ polyVal (Polynomial.X : k[X]) (f j) := by
  refine ⟨hN ▸ (basePDecomp_sum_ne_zero_and_deg_le hp f hj).2, ?_⟩
  obtain ⟨M, hM⟩ := pow_polyVal_dvd p N; obtain ⟨g, hg⟩ := exists_basePDecomp hp M
  have hN' : ∑ i : Fin p.natDegree, Polynomial.X ^ i.val * (f i).comp p =
      ∑ i : Fin p.natDegree, Polynomial.X ^ i.val * (Polynomial.X ^ polyVal p N * g i).comp p := by
    conv_lhs => rw [← hN, hM, hg]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.mul_comp, Polynomial.X_pow_comp]; ring
  exact (pow_dvd_iff_le_polyVal (by simp) hj).mp
    ⟨g j, congrFun (eq_of_sum_X_pow_mul_comp_eq hp hN') j⟩

private lemma polyVal_comp_of_coeff_zero_ne_zero {p M : k[X]} (hp : 0 < p.natDegree)
    (hM : M.coeff 0 ≠ 0) : polyVal p (M.comp p) = 0 := by
  rw [polyVal_eq_iff hp (comp_ne_zero_of_natDegree_pos hp fun h ↦ hM (by simp [h])),
    pow_zero, pow_one]
  refine ⟨one_dvd _, fun hdvd ↦ ?_⟩
  have hcomp : M.comp p = Polynomial.C (M.coeff 0) + p * M.divX.comp p := by
    conv_lhs => rw [show M = Polynomial.C (M.coeff 0) + Polynomial.X * M.divX from by
      rw [add_comm, Polynomial.X_mul_divX_add]]
    rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
  have hle := Polynomial.natDegree_le_of_dvd
    (eq_sub_of_add_eq hcomp.symm ▸ dvd_sub hdvd (dvd_mul_right _ _)) (Polynomial.C_ne_zero.mpr hM)
  rw [Polynomial.natDegree_C] at hle; omega

private lemma padicLittlewoodInf_substInv_le {q : ℝ} (hq : 1 < q) {p : k[X]}
    (hp : 0 < p.natDegree) {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) :
    padicLittlewoodInf q p (substInv p Θ) ≤ (tAdicLittlewoodInf q Θ) ^ p.natDegree := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  let a := padicLittlewoodInf q p (substInv p Θ); let s := tAdicLittlewoodInf q Θ
  have hbound : ∀ M : k[X], M ≠ 0 → a ≤ (padicLittlewoodProd q Polynomial.X Θ M) ^ p.natDegree := by
    intro M hM; have hcomp_ne : M.comp p ≠ 0 := comp_ne_zero_of_natDegree_pos hp hM
    obtain ⟨M₀, hM₀, hMeq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hM
    have hval : polyVal p (M.comp p) = M.natTrailingDegree := by
      conv_lhs => rw [hMeq]
      rw [Polynomial.mul_comp, Polynomial.X_pow_comp,
        polyVal_mul_pow hp (comp_ne_zero_of_natDegree_pos hp fun h ↦ hM₀ (by simp [h])),
        polyVal_comp_of_coeff_zero_ne_zero hp hM₀, add_zero]
    have hfac3 : infNorm q (infFracPart k (toInf k (M.comp p) * substInv p Θ)) =
        (infNorm q (infFracPart k (toInf k M * Θ))) ^ p.natDegree := by
      rw [toInf_apply, toInf_apply, infFracPart_toLaurentInf_comp_mul_substInv hp hΘ M,
        ← toInf_apply]
      set R := infFracPart k (toInf k M * Θ); rcases eq_or_ne R 0 with hR | hR
      · rw [hR, substInv_zero, infNorm_zero, zero_pow hp.ne']
      · obtain ⟨hsub_ne, hsub_deg⟩ := infDeg_substInv hp
          (fun _ hn ↦ by rw [coeff_infFracPart, ite_eq_right (by omega)]) hR
        rw [infNorm_of_ne_zero q hsub_ne, infNorm_of_ne_zero q hR, hsub_deg, mul_comm,
          zpow_mul, zpow_natCast]
    refine (padicLittlewoodInf_le_of_ne_zero hq0.le p (substInv p Θ) hcomp_ne).trans_eq ?_
    rw [padicLittlewoodProd_def, padicLittlewoodProd_def, infNorm_toLaurentInf_poly q hcomp_ne,
      infNorm_toLaurentInf_poly q hM, Polynomial.natDegree_comp, pow_mul, ← toInf_apply,
      ← toInf_apply, hfac3, polyPadicNorm_of_ne_zero q p hcomp_ne, polyPadicNorm_X q hM, hval,
      mul_pow, mul_pow]; congr 2
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]; congr 1; ring
  by_contra hgt
  obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_pow p.natDegree).continuousAt :
      Filter.Tendsto (fun x : ℝ ↦ x ^ p.natDegree) (nhds s) (nhds (s ^ p.natDegree))).eventually
      (gt_mem_nhds (lt_of_not_ge hgt)))
  let g : {f : k[X] // f ≠ 0} → ℝ := fun M ↦ padicLittlewoodProd q Polynomial.X Θ M.val
  have hg_ne : (Set.range g).Nonempty := ⟨g ⟨1, one_ne_zero⟩, ⟨⟨1, one_ne_zero⟩, rfl⟩⟩
  obtain ⟨_, ⟨M, rfl⟩, hMlt⟩ := exists_lt_of_csInf_lt hg_ne
    (show sInf (Set.range g) < s + δ by change tAdicLittlewoodInf q Θ < s + δ; linarith)
  have hs_le : s ≤ g M := padicLittlewoodInf_le_of_ne_zero hq0.le Polynomial.X Θ M.property
  exact (hbound M.val M.property).not_gt <| hδ <| by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_le)]; linarith

private lemma le_padicLittlewoodInf_substInv {q : ℝ} (hq : 1 < q) {p : k[X]}
    (hp : 0 < p.natDegree) {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) :
    (tAdicLittlewoodInf q Θ) ^ p.natDegree ≤ padicLittlewoodInf q p (substInv p Θ) := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  rw [le_padicLittlewoodInf_iff hq0.le]; intro N hN; obtain ⟨f, hNeq⟩ := exists_basePDecomp hp N
  let Q (j : Fin p.natDegree) := infPolyPart k (toInf k (f j) * Θ)
  let R (j : Fin p.natDegree) := infFracPart k (toInf k (f j) * Θ)
  let T (j : Fin p.natDegree) := toInf k (Polynomial.X ^ j.val) * substInv p (R j)
  have hR_frac (j : Fin p.natDegree) : ∀ n ≤ 0, (R j).coeff n = 0 := fun n hn ↦ by
    rw [coeff_infFracPart, ite_eq_right (by omega)]
  have hT_deg (j : Fin p.natDegree) (hRj : R j ≠ 0) :
      T j ≠ 0 ∧ infDeg (T j) = (j.val : ℤ) + p.natDegree * infDeg (R j) := by
    obtain ⟨hsub_ne, hsub_deg⟩ := infDeg_substInv hp (hR_frac j) hRj
    have hX_ne : toInf k (Polynomial.X ^ j.val) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero j.val (toInf_ne_zero (by simp))
    exact ⟨mul_ne_zero hX_ne hsub_ne, by rw [infDeg_mul hX_ne hsub_ne, toInf_apply,
      infDeg_toLaurentInf_poly, Polynomial.natDegree_X_pow, hsub_deg]⟩
  have hT_frac (j : Fin p.natDegree) : ∀ n ≤ 0, (T j).coeff n = 0 := by
    rcases eq_or_ne (R j) 0 with hRj | hRj; · simp [T, hRj]
    obtain ⟨hTne, hTdeg⟩ := hT_deg j hRj
    have hRdeg : infDeg (R j) ≤ -1 := by_contra fun hlt ↦ hRj <| by
      have h0 := (hR_frac j) (R j).order (by rw [infDeg_def] at hlt; omega)
      rwa [← infSgn_def, infSgn_eq_zero_iff] at h0
    have hTdeg_le : infDeg (T j) ≤ -1 := by
      rw [hTdeg]; have hj_lt : (j.val : ℤ) < p.natDegree := Int.ofNat_lt.mpr j.isLt; nlinarith
    exact fun n hn ↦ (infDeg_le_iff_forall_coeff_eq_zero hTne).mp hTdeg_le n (by omega)
  have hsplit : toInf k N * substInv p Θ =
      toInf k (∑ j : Fin p.natDegree, Polynomial.X ^ j.val * (Q j).comp p) +
        ∑ j : Fin p.natDegree, T j := by
    calc toInf k N * substInv p Θ
        = ∑ j : Fin p.natDegree, toInf k (Polynomial.X ^ j.val) *
            (toInf k ((f j).comp p) * substInv p Θ) := by
          conv_lhs => rw [hNeq]
          simp_rw [map_sum, map_mul, Finset.sum_mul, mul_assoc]
      _ = ∑ j : Fin p.natDegree, (toInf k (Polynomial.X ^ j.val * (Q j).comp p) + T j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [toInf_apply ((f j).comp p), toLaurentInf_comp_mul_substInv hp hΘ (f j), mul_add]
            simp_rw [← toInf_apply]; rw [← map_mul]
      _ = _ := by rw [Finset.sum_add_distrib, map_sum]
  have hfrac_eq : infFracPart k (toInf k N * substInv p Θ) = ∑ j : Fin p.natDegree, T j :=
    (infPolyPart_eq_and_infFracPart_eq_of_eq_add hsplit fun n hn ↦ by
      rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun j _ ↦ hT_frac j n hn).2
  by_cases hR_ex : ∃ j : Fin p.natDegree, R j ≠ 0
  · obtain ⟨j, hRj⟩ := hR_ex; have hfj : f j ≠ 0 := fun h ↦ hRj (by simp [R, h])
    have hT_inj : ∀ a ∈ (Finset.univ : Finset (Fin p.natDegree)),
        ∀ b ∈ (Finset.univ : Finset (Fin p.natDegree)),
        T a ≠ 0 → T b ≠ 0 → a ≠ b → infDeg (T a) ≠ infDeg (T b) := by
      intro a _ b _ ha0 hb0 hab heq
      rw [(hT_deg a fun h ↦ ha0 (by simp [T, h])).2,
        (hT_deg b fun h ↦ hb0 (by simp [T, h])).2] at heq
      have hmod := congrArg (· % (p.natDegree : ℤ)) heq
      rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg a.val) (Int.ofNat_lt.mpr a.isLt),
        Int.emod_eq_of_lt (Int.natCast_nonneg b.val) (Int.ofNat_lt.mpr b.isLt)] at hmod
      exact hab (Fin.ext (Int.ofNat.inj hmod))
    obtain ⟨hRtot_ne, hRtot_deg⟩ := sum_ne_zero_and_deg_le infDeg
      (fun x y hx hy h ↦ ⟨add_ne_zero_of_infDeg_lt h, infDeg_add_eq_left hx hy h⟩) Finset.univ T
      hT_inj (Finset.mem_univ j) (hT_deg j hRj).1
    rw [← hfrac_eq] at hRtot_ne hRtot_deg; rw [(hT_deg j hRj).2] at hRtot_deg
    obtain ⟨hdeg_le, hval_le⟩ := basePDecomp_natDegree_and_polyVal hp hNeq hfj
    refine (pow_le_pow_left₀ (padicLittlewoodInf_nonneg hq0.le _ _)
      (padicLittlewoodInf_le_of_ne_zero hq0.le Polynomial.X Θ hfj) p.natDegree).trans ?_
    have hLHS : (padicLittlewoodProd q (Polynomial.X : k[X]) Θ (f j)) ^ p.natDegree =
        q ^ ((p.natDegree : ℤ) * ((f j).natDegree : ℤ) -
          (p.natDegree : ℤ) * (polyVal (Polynomial.X : k[X]) (f j) : ℤ) +
          (p.natDegree : ℤ) * infDeg (R j)) := by
      rw [padicLittlewoodProd_def, ← toInf_apply, toInf_apply (f j),
        infNorm_toLaurentInf_poly q hfj, polyPadicNorm_X q hfj, ← polyVal_X_eq_natTrailingDegree,
        ← toInf_apply, infNorm_of_ne_zero q hRj, ← zpow_natCast q (f j).natDegree,
        ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne', ← zpow_natCast, ← zpow_mul]; congr 1; ring
    have hRHS : padicLittlewoodProd q p (substInv p Θ) N =
        q ^ ((N.natDegree : ℤ) - (p.natDegree : ℤ) * (polyVal p N : ℤ) +
          infDeg (infFracPart k (toInf k N * substInv p Θ))) := by
      rw [padicLittlewoodProd_def, infNorm_toLaurentInf_poly q hN, polyPadicNorm_of_ne_zero q p hN,
        ← toInf_apply, infNorm_of_ne_zero q hRtot_ne, ← zpow_natCast q N.natDegree, ← zpow_natCast,
        ← zpow_mul, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']; congr 1; ring
    rw [hLHS, hRHS, zpow_le_zpow_iff_right₀ hq]
    have h1 : (p.natDegree : ℤ) * (f j).natDegree ≤ N.natDegree := by
      exact_mod_cast (Nat.le_add_left _ _).trans hdeg_le
    have h2 : (p.natDegree : ℤ) * polyVal p N ≤
        (p.natDegree : ℤ) * polyVal (Polynomial.X : k[X]) (f j) := by
      exact_mod_cast Nat.mul_le_mul_left p.natDegree hval_le
    linarith [Int.natCast_nonneg j.val]
  · push Not at hR_ex
    obtain ⟨j, hfj⟩ : ∃ j : Fin p.natDegree, f j ≠ 0 := by
      by_contra h_all; push Not at h_all
      exact hN (hNeq ▸ Finset.sum_eq_zero fun j _ ↦ by simp [h_all j])
    have hprod0 : padicLittlewoodProd q (Polynomial.X : k[X]) Θ (f j) = 0 := by
      rw [padicLittlewoodProd_def, ← toInf_apply]
      change _ * _ * infNorm q (R j) = 0; rw [hR_ex j, infNorm_zero, mul_zero]
    rw [tAdicLittlewoodInf_def,
      le_antisymm ((padicLittlewoodInf_le_of_ne_zero hq0.le _ _ hfj).trans_eq hprod0)
        (padicLittlewoodInf_nonneg hq0.le _ _), zero_pow hp.ne']
    exact padicLittlewoodProd_nonneg hq0.le p (substInv p Θ) N

/-- **Robertson's Substitution Theorem**:
$\mathrm{inf}_p(\Theta(p)) = \mathrm{inf}_T(\Theta)^{\deg p}$. -/
theorem padicLittlewoodInf_substInv_eq_pow {q : ℝ} (hq : 1 < q) {p : k[X]}
    (hp : 0 < p.natDegree) {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) :
    padicLittlewoodInf q p (substInv p Θ) = (tAdicLittlewoodInf q Θ) ^ p.natDegree :=
  le_antisymm (padicLittlewoodInf_substInv_le hq hp hΘ) (le_padicLittlewoodInf_substInv hq hp hΘ)

/-- Exact exponent corollary: if $\mathrm{inf}_T(\Theta) = q^{-l}$, then
$\mathrm{inf}_p(\Theta(p)) = q^{-l \deg p}$. -/
theorem padicLittlewoodInf_substInv_eq_zpow {q : ℝ} (hq : 1 < q) {p : k[X]}
    (hp : 0 < p.natDegree) {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0) {l : ℤ}
    (hinf : tAdicLittlewoodInf q Θ = q ^ (-l)) :
    padicLittlewoodInf q p (substInv p Θ) = q ^ (-(l * p.natDegree)) := by
  rw [padicLittlewoodInf_substInv_eq_pow hq hp hΘ, hinf, ← zpow_natCast, ← zpow_mul]; congr 1; ring

/-- Counterexample transfer: if $\Theta$ fails $t$-LC, then $\Theta(p)$ fails $p(t)$-LC. -/
theorem not_satisfiesPadicLittlewood_substInv {q : ℝ} (hq : 1 < q) {p : k[X]}
    (hp : 0 < p.natDegree) {Θ : LaurentSeries k} (hΘ : ∀ n ≤ 0, Θ.coeff n = 0)
    (hfail : ¬ SatisfiesTAdicLittlewood q Θ) : ¬ SatisfiesPadicLittlewood q p (substInv p Θ) :=
  fun hsat ↦ hfail <| by
    rw [satisfiesTAdicLittlewood_def, satisfiesPadicLittlewood_def, ← tAdicLittlewoodInf_def]
    rw [satisfiesPadicLittlewood_def, padicLittlewoodInf_substInv_eq_pow hq hp hΘ] at hsat
    exact eq_zero_of_pow_eq_zero hsat

/-- Active witness for `substInv` and Robertson's theorem over $\mathbb{F}_2$. -/
theorem satisfiesPadicLittlewood_substInv_inv_X_zmod2 :
    let p : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    let Θ : LaurentSeries (ZMod 2) := HahnSeries.single (1 : ℤ) 1
    (0 < p.natDegree ∧ ∀ n ≤ (0 : ℤ), Θ.coeff n = 0) ∧
      padicLittlewoodInf 2 p (substInv p Θ) = (tAdicLittlewoodInf 2 Θ) ^ p.natDegree ∧
      SatisfiesPadicLittlewood 2 p (substInv p Θ) := by
  intro p Θ; have hp : 0 < p.natDegree := by
    have : p.natDegree = 2 := by dsimp only [p]; compute_degree!
    omega
  have hΘ : ∀ n ≤ (0 : ℤ), Θ.coeff n = 0 := fun n hn ↦ by
    dsimp only [Θ]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
  have hpow := padicLittlewoodInf_substInv_eq_pow (by norm_num : (1 : ℝ) < 2) hp hΘ
  have hsatT : tAdicLittlewoodInf 2 Θ = 0 := satisfiesPadicLittlewood_inv_X_zmod2 Polynomial.X
  exact ⟨⟨hp, hΘ⟩, hpow, by rw [satisfiesPadicLittlewood_def, hpow, hsatT, zero_pow hp.ne']⟩
end Substitution
end LaurentSeries
