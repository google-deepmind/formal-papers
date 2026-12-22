module

public import PaperLib.RingTheory.NovikovSeries.Residue
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Henselian

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.NovikovSeries.Field
import TauCeti.RingTheory.NovikovSeries.LeadingTerm

/-!
# Newton Iteration, Unconditional Henselianity, Idempotent Lifting, and Root Extraction

Let `R` be a commutative ring, `H` an additive commutative monoid, and `N : H →+ ℝ` a period
homomorphism. When the period image `N(H)` is dense in `ℝ`, the positive-period ideal
`posIdeal R N` (`Λ₊(R, H, N)`) of `nonnegSubring R N` (`Λ₀(R, H, N)`) can be idempotent
(`Λ₊² = Λ₊ ≠ 0`), so `nonnegSubring R N` is not `posIdeal R N`-adically separated and adic
Hensel's lemma (`IsAdicComplete.henselianRing`) does not apply to `posIdeal R N`.

Nevertheless, every individual element of `posIdeal R N` lies in a strictly positive period ideal
`periodIdeal R N C` (`C > 0`), whose powers satisfy
`(periodIdeal R N C) ^ m ≤ periodIdeal R N (m • C)` with `m • C → +∞`. Exploiting this quadratic
period-filtration decay in Newton's iteration inside
the complete Hausdorff linearly topologized ring `nonnegSubring R N`, this module establishes:

1. **Sharp-cutoff Newton lifting and unconditional `HenselianRing` instance**:
   - `exists_isRoot_and_sub_mem_periodIdeal` and `existsUnique_isRoot_and_sub_mem_periodIdeal`:
     for any polynomial `f ∈ (nonnegSubring R N)[X]` (monic or not), `a₀ : nonnegSubring R N`, and
     `C > 0` with `f.eval a₀ ∈ periodIdeal R N C` and invertible derivative `f'.eval a₀` (or unit
     period-zero slice), there exists a unique root `a` of `f` with `a - a₀ ∈ periodIdeal R N C`.
   - `instHenselianRingNonnegSubring`: `(nonnegSubring R N, posIdeal R N)` is unconditionally a
     Henselian pair, with unique non-monic simple-root lifting
     `existsUnique_isRoot_and_sub_mem_posIdeal` and `existsUnique_isRoot_and_periodZeroSlice_eq`.
2. **Henselian local ring equivalence**:
   - `henselianLocalRing_nonnegSubring_iff_of_ker_eq_bot`,
     `henselianLocalRing_nonnegSubring_of_ker_eq_bot`,
     `henselianLocalRing_nonnegSubring_iff_of_injective`,
     `henselianLocalRing_nonnegSubring_of_injective`, and
     `henselianLocalRing_nonnegSubring_field`: when `ker N = {0}`, the nonnegative Novikov
     subring is a Henselian local ring if and only if `R` is a Henselian local ring; in particular,
     over any field `F` with `ker N = {0}`, `nonnegSubring F N` is a Henselian local ring.
3. **Characteristic-free idempotent lifting and rigidity**:
   - `eq_ofPeriodKernel_periodZeroSlice_of_isIdempotentElem`, `idempotentNonnegSubringEquiv`,
     `eq_constNonnegSubring_of_isIdempotentElem`, and `idempotentNonnegSubringConstEquiv`:
     canonical bijections between idempotents of `nonnegSubring R N` and idempotents of `R[ker N]`
     (and of `R` when `ker N = {0}`), showing every idempotent in `nonnegSubring R N` is supported
     in period `0`.
   - `isIdempotentElem_iff_eq_zero_or_eq_one`: whenever `R[H]` has no zero divisors, the full
     Novikov ring `NovikovSeries R H N` has only the trivial idempotents `0` and `1`.
4. **Root extraction on principal units and Novikov fields**:
   - `existsUnique_pow_eq_and_sub_one_mem_periodIdeal`, `existsUnique_principalUnit_pow_eq`, and
     `principalUnitPowMulEquiv`: when `IsUnit (n : R)`, `n`-th powers define a multiplicative
     group automorphism of `(posIdeal R N).principalUnitGroup` preserving every positive period
     filtration step `periodIdeal R N C` (`C > 0`).
   - `exists_pow_eq_of_isAlgClosed`: over an algebraically closed field `F` and an `n`-divisible
     abelian group `H` with injective `N : H →+ ℝ` and `(n : F) ≠ 0`, every series in
     `NovikovSeries F H N` admits an `n`-th root.
5. **Nontrivial dense-period, mixed-characteristic, and Novikov-field witnesses**:
   - Concrete simple-root lifting on the dense-period Novikov subring
     `nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom`, nontrivial idempotent classification on
     `nonnegSubring (ZMod 6) (Int.castAddHom ℝ)`, and nonzero root extraction in
     `NovikovSeries (AlgebraicClosure ℚ) ℚ (Rat.castHom ℝ).toAddMonoidHom`.

## Main declarations

- `TauCeti.NovikovSeries.eq_of_isRoot_of_sub_mem_posIdeal`,
  `TauCeti.NovikovSeries.exists_isRoot_and_sub_mem_periodIdeal`,
  `TauCeti.NovikovSeries.existsUnique_isRoot_and_sub_mem_periodIdeal`
- `TauCeti.NovikovSeries.instHenselianRingNonnegSubring`,
  `TauCeti.NovikovSeries.existsUnique_isRoot_and_sub_mem_posIdeal`,
  `TauCeti.NovikovSeries.existsUnique_isRoot_and_periodZeroSlice_eq`
- `TauCeti.NovikovSeries.henselianLocalRing_nonnegSubring_iff_of_ker_eq_bot`,
  `TauCeti.NovikovSeries.henselianLocalRing_nonnegSubring_of_ker_eq_bot`,
  `TauCeti.NovikovSeries.henselianLocalRing_nonnegSubring_iff_of_injective`,
  `TauCeti.NovikovSeries.henselianLocalRing_nonnegSubring_of_injective`,
  `TauCeti.NovikovSeries.henselianLocalRing_nonnegSubring_field`,
  `TauCeti.NovikovSeries.henselianLocalRing_nonnegSubring_field_of_injective`
- `TauCeti.NovikovSeries.eq_ofPeriodKernel_periodZeroSlice_of_isIdempotentElem`,
  `TauCeti.NovikovSeries.idempotentNonnegSubringEquiv`,
  `TauCeti.NovikovSeries.eq_constNonnegSubring_of_isIdempotentElem`,
  `TauCeti.NovikovSeries.idempotentNonnegSubringConstEquiv`,
  `TauCeti.NovikovSeries.isIdempotentElem_iff_eq_zero_or_eq_one`
- `TauCeti.NovikovSeries.existsUnique_pow_eq_and_sub_one_mem_periodIdeal`,
  `TauCeti.NovikovSeries.existsUnique_principalUnit_pow_eq`,
  `TauCeti.NovikovSeries.principalUnitPowHom`,
  `TauCeti.NovikovSeries.principalUnitPowMulEquiv`,
  `TauCeti.NovikovSeries.exists_pow_eq_of_isAlgClosed`
- `TauCeti.NovikovSeries.existsUnique_sq_add_eq_single_rat_dense`,
  `TauCeti.NovikovSeries.exists_nontrivial_idempotent_zmod_six`,
  `TauCeti.NovikovSeries.exists_sq_eq_single_algClosure_rat_dense`

## References

* Mohammed Abouzaid, Yohsuke Imagi, *Nearby Special Lagrangians*, arXiv:2112.10385 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology Polynomial

namespace TauCeti.NovikovSeries

/-! ### Sharp-cutoff Newton iteration and unconditional Henselian pair -/

section HenselianPair

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

private lemma isClosed_periodIdeal (C : ℝ) :
    IsClosed (periodIdeal R N C : Set (nonnegSubring R N)) := by
  have hpre : (periodIdeal R N C : Set (nonnegSubring R N)) =
      Subtype.val ⁻¹' (periodFiltration R N C : Set (NovikovSeries R H N)) := by
    ext a
    exact mem_periodIdeal
  rw [hpre]
  exact (isClosed_periodFiltration C).preimage continuous_subtypeVal

private lemma tendsto_zero_of_mem_periodIdeal_two_pow {u : ℕ → nonnegSubring R N} {C : ℝ}
    (hC : 0 < C) (hu : ∀ n, u n ∈ periodIdeal R N ((2 ^ n : ℕ) • C)) :
    Tendsto u atTop (𝓝 0) := by
  refine hasBasis_nhds_zero_nonnegSubring.tendsto_right_iff.2 fun D _ ↦ ?_
  obtain ⟨m, hm⟩ := Archimedean.arch D hC
  filter_upwards [eventually_ge_atTop m] with n hn
  have hle : D ≤ (2 ^ n : ℕ) • C :=
    hm.trans (nsmul_le_nsmul_left hC.le (hn.trans Nat.lt_two_pow_self.le))
  exact antitone_periodFiltration hle (mem_periodIdeal.1 (hu n))

private lemma isUnit_derivative_eval_of_sub_mem_posIdeal (f : (nonnegSubring R N)[X])
    {a₀ b : nonnegSubring R N} (hu : IsUnit (f.derivative.eval a₀))
    (hb : b - a₀ ∈ posIdeal R N) : IsUnit (f.derivative.eval b) := by
  obtain ⟨q, hq⟩ := sub_dvd_eval_sub b a₀ f.derivative
  have hdiff : f.derivative.eval b - f.derivative.eval a₀ ∈ posIdeal R N := by
    rw [hq]
    exact (posIdeal R N).mul_mem_right q hb
  rw [← periodZeroSlice_eq_zero_iff, _root_.map_sub, sub_eq_zero] at hdiff
  exact isUnit_periodZeroSlice_iff.1 (hdiff ▸ isUnit_periodZeroSlice_iff.2 hu)

/-- The quotient map modulo `posIdeal R N` reflects and preserves units of `nonnegSubring R N`. -/
@[grind =]
theorem isUnit_quotient_posIdeal_mk_iff {a : nonnegSubring R N} :
    IsUnit (Ideal.Quotient.mk (posIdeal R N) a) ↔ IsUnit a := by
  have := _root_.isLocalHom_of_le_jacobson (posIdeal_le_jacobson (R := R) (N := N))
  exact isUnit_map_iff (Ideal.Quotient.mk (posIdeal R N)) a

/-- **Uniqueness of simple roots modulo `posIdeal`**: if `a` and `b` are roots of an arbitrary
polynomial `f ∈ (nonnegSubring R N)[X]` with `b - a ∈ posIdeal R N` and `f'.eval a` a unit in
`nonnegSubring R N`, then `b = a`. -/
theorem eq_of_isRoot_of_sub_mem_posIdeal (f : (nonnegSubring R N)[X])
    {a b : nonnegSubring R N} (ha : f.IsRoot a) (hb : f.IsRoot b)
    (hu : IsUnit (f.derivative.eval a)) (hba : b - a ∈ posIdeal R N) : b = a := by
  obtain ⟨q, hq⟩ := exists_mul_sq_add_linear_part_eq_eval_add f a (b - a)
  rw [add_sub_cancel, hb.eq_zero, ha.eq_zero, add_zero] at hq
  have hfac : (q * (b - a) + f.derivative.eval a) * (b - a) = 0 := by
    linear_combination hq
  have hunit : IsUnit (q * (b - a) + f.derivative.eval a) := by
    apply isUnit_periodZeroSlice_iff.1
    rw [_root_.map_add, _root_.map_mul, periodZeroSlice_eq_zero_iff.2 hba, mul_zero, zero_add]
    exact isUnit_periodZeroSlice_iff.2 hu
  exact sub_eq_zero.1 (hunit.mul_right_eq_zero.1 hfac)

/-- **Sharp-cutoff Newton root lifting**: for any polynomial `f ∈ (nonnegSubring R N)[X]` (monic
or not), approximate root `a₀ : nonnegSubring R N`, and positive period cutoff `0 < C` such that
`f.eval a₀ ∈ periodIdeal R N C` and `IsUnit (f.derivative.eval a₀)`, Newton iteration converges in
`nonnegSubring R N` to a root `a` of `f` satisfying `a - a₀ ∈ periodIdeal R N C`. -/
theorem exists_isRoot_and_sub_mem_periodIdeal (f : (nonnegSubring R N)[X])
    {a₀ : nonnegSubring R N} {C : ℝ} (hC : 0 < C)
    (hf : f.eval a₀ ∈ periodIdeal R N C) (hu : IsUnit (f.derivative.eval a₀)) :
    ∃ a : nonnegSubring R N, f.IsRoot a ∧ a - a₀ ∈ periodIdeal R N C := by
  classical
  let f' := f.derivative
  let c : ℕ → nonnegSubring R N :=
    fun n ↦ Nat.recOn n a₀ fun _ b ↦ b - f.eval b * Ring.inverse (f'.eval b)
  have hc_zero : c 0 = a₀ := rfl
  have hc_succ (n : ℕ) :
      c (n + 1) = c n - f.eval (c n) * Ring.inverse (f'.eval (c n)) := rfl
  have hstep : ∀ n, c n - a₀ ∈ periodIdeal R N C ∧
      f.eval (c n) ∈ periodIdeal R N ((2 ^ n : ℕ) • C) := by
    intro n
    induction n with
    | zero =>
      rw [hc_zero, pow_zero, one_nsmul, sub_self]
      exact ⟨(periodIdeal R N C).zero_mem, hf⟩
    | succ n ih =>
      have hc_pos : c n - a₀ ∈ posIdeal R N := periodIdeal_le_posIdeal hC ih.1
      have hun : IsUnit (f'.eval (c n)) :=
        isUnit_derivative_eval_of_sub_mem_posIdeal f hu hc_pos
      set δ : nonnegSubring R N := -(f.eval (c n) * Ring.inverse (f'.eval (c n)))
      have hδ_eq : c (n + 1) = c n + δ := by simp [hc_succ, δ, sub_eq_add_neg]
      have hδ_mem : δ ∈ periodIdeal R N ((2 ^ n : ℕ) • C) :=
        (periodIdeal R N _).neg_mem ((periodIdeal R N _).mul_mem_right _ ih.2)
      have hpow_ge : C ≤ (2 ^ n : ℕ) • C := by
        simpa using nsmul_le_nsmul_left hC.le (Nat.one_le_two_pow (n := n))
      have hδ_C : δ ∈ periodIdeal R N C :=
        mem_periodIdeal.2 (antitone_periodFiltration hpow_ge (mem_periodIdeal.1 hδ_mem))
      refine ⟨?_, ?_⟩
      · have hsub : c (n + 1) - a₀ = (c n - a₀) + δ := by rw [hδ_eq]; ring
        rw [hsub]
        exact (periodIdeal R N C).add_mem ih.1 hδ_C
      · obtain ⟨q, hq⟩ := exists_mul_sq_add_linear_part_eq_eval_add f (c n) δ
        have hlin : f'.eval (c n) * δ + f.eval (c n) = 0 := by
          have hinv := Ring.mul_inverse_cancel (f'.eval (c n)) hun
          dsimp only [δ]
          linear_combination -(f.eval (c n)) * hinv
        have heval : f.eval (c (n + 1)) = q * δ ^ 2 := by
          rw [hδ_eq, ← hq, add_assoc, hlin, add_zero]
        have hsq : δ ^ 2 ∈ periodIdeal R N ((2 ^ (n + 1) : ℕ) • C) := by
          rw [mem_periodIdeal, SubmonoidClass.coe_pow, sq, pow_succ, mul_two, add_nsmul]
          exact mul_mem_periodFiltration (mem_periodIdeal.1 hδ_mem) (mem_periodIdeal.1 hδ_mem)
        rw [heval]
        exact (periodIdeal R N _).mul_mem_left q hsq
  have hcau : ∀ m k, m ≤ k → c k - c m ∈ periodIdeal R N ((2 ^ m : ℕ) • C) := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep_d : c (m + (d + 1)) - c (m + d) ∈ periodIdeal R N ((2 ^ (m + d) : ℕ) • C) := by
        rw [← add_assoc, hc_succ, sub_sub_cancel_left]
        exact (periodIdeal R N _).neg_mem ((periodIdeal R N _).mul_mem_right _ (hstep (m + d)).2)
      have hle : (2 ^ m : ℕ) • C ≤ (2 ^ (m + d) : ℕ) • C :=
        nsmul_le_nsmul_left hC.le (Nat.pow_le_pow_right (by positivity) (Nat.le_add_right m d))
      have hstep_m : c (m + (d + 1)) - c (m + d) ∈ periodIdeal R N ((2 ^ m : ℕ) • C) :=
        mem_periodIdeal.2 (antitone_periodFiltration hle (mem_periodIdeal.1 hstep_d))
      rw [← sub_add_sub_cancel (c (m + (d + 1))) (c (m + d)) (c m)]
      exact (periodIdeal R N _).add_mem hstep_m ih
  let cVal : ℕ → NovikovSeries R H N := fun n ↦ (c n).val
  have hcau_seq : CauchySeq cVal := by
    rw [hasBasis_uniformity.cauchySeq_iff']
    intro D _
    obtain ⟨m, hm⟩ := Archimedean.arch D hC
    refine ⟨m, fun k hk ↦ ?_⟩
    have hle : D ≤ (2 ^ m : ℕ) • C :=
      hm.trans (nsmul_le_nsmul_left hC.le Nat.lt_two_pow_self.le)
    have hmem : cVal k - cVal m ∈ periodFiltration R N D :=
      antitone_periodFiltration hle (mem_periodIdeal.1 (hcau m k hk))
    simpa [Set.mem_ofPred_eq] using neg_mem hmem
  obtain ⟨a_raw, ha_raw⟩ := cauchySeq_tendsto_of_complete hcau_seq
  let a : nonnegSubring R N :=
    ⟨a_raw, isClosed_nonnegSubring.mem_of_tendsto ha_raw
      (Eventually.of_forall fun n ↦ (c n).property)⟩
  have ha : Tendsto c atTop (𝓝 a) := Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 ha_raw
  refine ⟨a, ?_, ?_⟩
  · have hfeval : Tendsto (fun n ↦ f.eval (c n)) atTop (𝓝 (f.eval a)) :=
      (f.continuousAt (a := a)).tendsto.comp ha
    have hfzero : Tendsto (fun n ↦ f.eval (c n)) atTop (𝓝 0) :=
      tendsto_zero_of_mem_periodIdeal_two_pow hC fun n ↦ (hstep n).2
    exact tendsto_nhds_unique hfeval hfzero
  · exact (isClosed_periodIdeal C).mem_of_tendsto (ha.sub tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (hstep n).1)

/-- **Unique sharp-cutoff Newton root lifting**: for any polynomial `f ∈ (nonnegSubring R N)[X]`,
`a₀ : nonnegSubring R N`, and `0 < C` with `f.eval a₀ ∈ periodIdeal R N C` and
`IsUnit (f.derivative.eval a₀)`, there exists a unique root `a` of `f` satisfying
`a - a₀ ∈ periodIdeal R N C`. -/
theorem existsUnique_isRoot_and_sub_mem_periodIdeal (f : (nonnegSubring R N)[X])
    {a₀ : nonnegSubring R N} {C : ℝ} (hC : 0 < C)
    (hf : f.eval a₀ ∈ periodIdeal R N C) (hu : IsUnit (f.derivative.eval a₀)) :
    ∃! a : nonnegSubring R N, f.IsRoot a ∧ a - a₀ ∈ periodIdeal R N C := by
  obtain ⟨a, hroot, ha⟩ := exists_isRoot_and_sub_mem_periodIdeal f hC hf hu
  have ha_pos : a - a₀ ∈ posIdeal R N := periodIdeal_le_posIdeal hC ha
  have hua : IsUnit (f.derivative.eval a) :=
    isUnit_derivative_eval_of_sub_mem_posIdeal f hu ha_pos
  refine ⟨a, ⟨hroot, ha⟩, fun b ⟨hbroot, hb⟩ ↦ ?_⟩
  have hb_pos : b - a₀ ∈ posIdeal R N := periodIdeal_le_posIdeal hC hb
  have hba : b - a ∈ posIdeal R N := by
    have : b - a = (b - a₀) - (a - a₀) := by ring
    rw [this]
    exact (posIdeal R N).sub_mem hb_pos ha_pos
  exact eq_of_isRoot_of_sub_mem_posIdeal f hroot hbroot hua hba

/-- Variant of `existsUnique_isRoot_and_sub_mem_periodIdeal` phrased via invertibility of the
period-zero slice `periodZeroSlice (f.derivative.eval a₀)` in `R[ker N]`. -/
theorem existsUnique_isRoot_and_sub_mem_periodIdeal_of_periodZeroSlice
    (f : (nonnegSubring R N)[X]) {a₀ : nonnegSubring R N} {C : ℝ} (hC : 0 < C)
    (hf : f.eval a₀ ∈ periodIdeal R N C)
    (hu : IsUnit (periodZeroSlice (f.derivative.eval a₀))) :
    ∃! a : nonnegSubring R N, f.IsRoot a ∧ a - a₀ ∈ periodIdeal R N C :=
  existsUnique_isRoot_and_sub_mem_periodIdeal f hC hf (isUnit_periodZeroSlice_iff.1 hu)

/-- **Unconditional Henselianity of `(nonnegSubring R N, posIdeal R N)`**: for every commutative
ring `R`, additive commutative monoid `H`, and period homomorphism `N : H →+ ℝ`, the nonnegative
Novikov subring is Henselian along its positive-period ideal `posIdeal R N`, without any
discreteness, injectivity, or adic-separatedness hypothesis on `N`. -/
instance instHenselianRingNonnegSubring :
    HenselianRing (nonnegSubring R N) (posIdeal R N) where
  jac := posIdeal_le_jacobson
  is_henselian f _ a₀ hf hu := by
    obtain ⟨C, hC, hfC⟩ := exists_pos_mem_periodFiltration_iff.2 (mem_posIdeal.1 hf)
    obtain ⟨a, hroot, haC⟩ := exists_isRoot_and_sub_mem_periodIdeal f hC
      (mem_periodIdeal.2 hfC) (isUnit_quotient_posIdeal_mk_iff.1 hu)
    exact ⟨a, hroot, periodIdeal_le_posIdeal hC haC⟩

/-- **Non-monic simple-root existence and uniqueness modulo `posIdeal`**: for any polynomial
`f ∈ (nonnegSubring R N)[X]` (monic or not) and `a₀ : nonnegSubring R N` with
`f.eval a₀ ∈ posIdeal R N` and `IsUnit (Ideal.Quotient.mk (posIdeal R N) (f.derivative.eval a₀))`,
there exists a unique `a : nonnegSubring R N` with `f.IsRoot a` and `a - a₀ ∈ posIdeal R N`. -/
theorem existsUnique_isRoot_and_sub_mem_posIdeal (f : (nonnegSubring R N)[X])
    {a₀ : nonnegSubring R N} (hf : f.eval a₀ ∈ posIdeal R N)
    (hu : IsUnit (Ideal.Quotient.mk (posIdeal R N) (f.derivative.eval a₀))) :
    ∃! a : nonnegSubring R N, f.IsRoot a ∧ a - a₀ ∈ posIdeal R N := by
  obtain ⟨C, hC, hfC⟩ := exists_pos_mem_periodFiltration_iff.2 (mem_posIdeal.1 hf)
  have hu' : IsUnit (f.derivative.eval a₀) := isUnit_quotient_posIdeal_mk_iff.1 hu
  obtain ⟨a, ⟨hroot, haC⟩, _⟩ :=
    existsUnique_isRoot_and_sub_mem_periodIdeal f hC (mem_periodIdeal.2 hfC) hu'
  have ha_pos : a - a₀ ∈ posIdeal R N := periodIdeal_le_posIdeal hC haC
  have hua : IsUnit (f.derivative.eval a) :=
    isUnit_derivative_eval_of_sub_mem_posIdeal f hu' ha_pos
  refine ⟨a, ⟨hroot, ha_pos⟩, fun b ⟨hbroot, hb_pos⟩ ↦ ?_⟩
  have hba : b - a ∈ posIdeal R N := by
    have : b - a = (b - a₀) - (a - a₀) := by ring
    rw [this]
    exact (posIdeal R N).sub_mem hb_pos ha_pos
  exact eq_of_isRoot_of_sub_mem_posIdeal f hroot hbroot hua hba

/-- Variant of `existsUnique_isRoot_and_sub_mem_posIdeal` phrased via invertibility of
`periodZeroSlice (f.derivative.eval a₀)` in `R[ker N]`. -/
theorem existsUnique_isRoot_and_sub_mem_posIdeal_of_periodZeroSlice
    (f : (nonnegSubring R N)[X]) {a₀ : nonnegSubring R N} (hf : f.eval a₀ ∈ posIdeal R N)
    (hu : IsUnit (periodZeroSlice (f.derivative.eval a₀))) :
    ∃! a : nonnegSubring R N, f.IsRoot a ∧ a - a₀ ∈ posIdeal R N :=
  existsUnique_isRoot_and_sub_mem_posIdeal f hf
    (isUnit_quotient_posIdeal_mk_iff.2 (isUnit_periodZeroSlice_iff.1 hu))

/-- Lifting a simple root directly from `R[ker N]` along `periodZeroSlice`: given any polynomial
`f ∈ (nonnegSubring R N)[X]` and `x₀ : R[ker N]` such that `(f.map periodZeroSlice).IsRoot x₀` and
`IsUnit ((f.map periodZeroSlice).derivative.eval x₀)`, there exists a unique root `a` of `f` in
`nonnegSubring R N` satisfying `periodZeroSlice a = x₀`. -/
theorem existsUnique_isRoot_and_periodZeroSlice_eq (f : (nonnegSubring R N)[X])
    {x₀ : AddMonoidAlgebra R (AddMonoidHom.mker N)}
    (hf : (f.map (periodZeroSlice (R := R) (N := N))).IsRoot x₀)
    (hu : IsUnit ((f.map (periodZeroSlice (R := R) (N := N))).derivative.eval x₀)) :
    ∃! a : nonnegSubring R N, f.IsRoot a ∧ periodZeroSlice a = x₀ := by
  let a₀ : nonnegSubring R N := ofPeriodKernel x₀
  have hfa₀ : f.eval a₀ ∈ posIdeal R N := by
    rw [← periodZeroSlice_eq_zero_iff, ← eval_map_apply, periodZeroSlice_ofPeriodKernel]
    exact hf.eq_zero
  have hua₀ : IsUnit (periodZeroSlice (f.derivative.eval a₀)) := by
    rwa [← eval_map_apply, ← derivative_map, periodZeroSlice_ofPeriodKernel]
  obtain ⟨a, ⟨hroot, ha_pos⟩, huniq⟩ :=
    existsUnique_isRoot_and_sub_mem_posIdeal_of_periodZeroSlice f hfa₀ hua₀
  have hslice_eq (b : nonnegSubring R N) :
      b - a₀ ∈ posIdeal R N ↔ periodZeroSlice b = x₀ := by
    rw [← periodZeroSlice_eq_zero_iff, _root_.map_sub, periodZeroSlice_ofPeriodKernel, sub_eq_zero]
  refine ⟨a, ⟨hroot, (hslice_eq a).1 ha_pos⟩, fun b ⟨hbroot, hbslice⟩ ↦
    huniq b ⟨hbroot, (hslice_eq b).2 hbslice⟩⟩

end HenselianPair

/-! ### Henselian local ring equivalence when `ker N = {0}` -/

section HenselianLocalRingIff

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

/-- **Two-way Henselian local ring criterion**: over a commutative ring `R` and additive
commutative monoid `H` with `ker N = {0}`, the nonnegative Novikov subring `nonnegSubring R N` is
a Henselian local ring if and only if `R` is a Henselian local ring. -/
theorem henselianLocalRing_nonnegSubring_iff_of_ker_eq_bot (hN : ∀ h : H, N h = 0 → h = 0) :
    HenselianLocalRing (nonnegSubring R N) ↔ HenselianLocalRing R := by
  refine ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩
  · have : IsLocalRing R := (isLocalRing_nonnegSubring_iff_of_ker_eq_bot (R := R) hN).1
      hH.toIsLocalRing
    exact (constantTermHom (R := R) hN).henselianLocalRing_of_surjective
      (constantTermHom_surjective hN)
  · have : IsLocalRing R := hH.toIsLocalRing
    let _ : IsLocalRing (nonnegSubring R N) := isLocalRing_nonnegSubring_of_ker_eq_bot (R := R) hN
    have hle : posIdeal R N ≤ IsLocalRing.maximalIdeal (nonnegSubring R N) :=
      posIdeal_le_maximalIdeal_nonnegSubring hN
    let e := quotientPosIdealConstRingEquiv (R := R) hN
    have : Nontrivial (nonnegSubring R N ⧸ posIdeal R N) := e.toRingHom.domain_nontrivial
    have : HenselianLocalRing (nonnegSubring R N ⧸ posIdeal R N) :=
      e.symm.toRingHom.henselianLocalRing_of_surjective e.symm.surjective
    have hmap_max :
        (IsLocalRing.maximalIdeal (nonnegSubring R N)).map (Ideal.Quotient.mk (posIdeal R N)) =
          IsLocalRing.maximalIdeal (nonnegSubring R N ⧸ posIdeal R N) :=
      IsLocalRing.map_maximalIdeal_of_surjective
        (Ideal.Quotient.mk (posIdeal R N)) Ideal.Quotient.mk_surjective
    have : HenselianRing (nonnegSubring R N ⧸ posIdeal R N)
        ((IsLocalRing.maximalIdeal (nonnegSubring R N)).map
          (Ideal.Quotient.mk (posIdeal R N))) := by
      rw [hmap_max]
      infer_instance
    have : HenselianRing (nonnegSubring R N) (IsLocalRing.maximalIdeal (nonnegSubring R N)) :=
      Ideal.henselianRing_of_quotient hle
    exact TauCeti.HenselianRing.henselianLocalRing (nonnegSubring R N)

/-- Over a commutative ring `R` and abelian group `G` with injective `M : G →+ ℝ`, the nonnegative
Novikov subring `nonnegSubring R M` is a Henselian local ring if and only if `R` is a Henselian
local ring. -/
theorem henselianLocalRing_nonnegSubring_iff_of_injective {G : Type*} [AddCommGroup G]
    {M : G →+ ℝ} (hM : Function.Injective M) :
    HenselianLocalRing (nonnegSubring R M) ↔ HenselianLocalRing R :=
  henselianLocalRing_nonnegSubring_iff_of_ker_eq_bot fun _ hh ↦ (map_eq_zero_iff M hM).1 hh

end HenselianLocalRingIff

section HenselianLocalRingForward

variable {R H : Type*} [CommRing R] [HenselianLocalRing R] [AddCommMonoid H] {N : H →+ ℝ}

/-- Over a Henselian local ring `R` with `ker N = {0}`, `nonnegSubring R N` is a Henselian local
ring. -/
theorem henselianLocalRing_nonnegSubring_of_ker_eq_bot (hN : ∀ h : H, N h = 0 → h = 0) :
    HenselianLocalRing (nonnegSubring R N) :=
  (henselianLocalRing_nonnegSubring_iff_of_ker_eq_bot hN).2 inferInstance

/-- Over a Henselian local ring `R` and abelian group `G` with injective `M : G →+ ℝ`,
`nonnegSubring R M` is a Henselian local ring. -/
theorem henselianLocalRing_nonnegSubring_of_injective {G : Type*} [AddCommGroup G]
    {M : G →+ ℝ} (hM : Function.Injective M) :
    HenselianLocalRing (nonnegSubring R M) :=
  henselianLocalRing_nonnegSubring_of_ker_eq_bot fun _ hh ↦ (map_eq_zero_iff M hM).1 hh

end HenselianLocalRingForward

section HenselianLocalRingField

variable {F H : Type*} [Field F] [AddCommMonoid H] {N : H →+ ℝ}

/-- Over any field `F` and additive commutative monoid `H` with `ker N = {0}`, the nonnegative
Novikov subring `nonnegSubring F N` is unconditionally a Henselian local ring. -/
theorem henselianLocalRing_nonnegSubring_field (hN : ∀ h : H, N h = 0 → h = 0) :
    HenselianLocalRing (nonnegSubring F N) :=
  henselianLocalRing_nonnegSubring_of_ker_eq_bot hN

/-- Over any field `F` and abelian group `G` with injective `M : G →+ ℝ`, the nonnegative Novikov
subring `nonnegSubring F M` is unconditionally a Henselian local ring. -/
theorem henselianLocalRing_nonnegSubring_field_of_injective {G : Type*} [AddCommGroup G]
    {M : G →+ ℝ} (hM : Function.Injective M) :
    HenselianLocalRing (nonnegSubring F M) :=
  henselianLocalRing_nonnegSubring_of_injective hM

end HenselianLocalRingField

/-! ### Characteristic-free idempotent lifting and rigidity -/

section Idempotents

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

/-- **Idempotent rigidity on `nonnegSubring R N`**: every idempotent element `e` of
`nonnegSubring R N` is supported purely in period `0`, i.e.,
`e = ofPeriodKernel (periodZeroSlice e)`. -/
theorem eq_ofPeriodKernel_periodZeroSlice_of_isIdempotentElem {e : nonnegSubring R N}
    (he : IsIdempotentElem e) : e = ofPeriodKernel (periodZeroSlice e) := by
  have he' : IsIdempotentElem (ofPeriodKernel (periodZeroSlice e)) :=
    (he.map periodZeroSlice).map ofPeriodKernel
  exact he.eq_of_commute_of_sub_mem_jacobson he' (Commute.all _ _)
    (posIdeal_le_jacobson (sub_ofPeriodKernel_periodZeroSlice_mem_posIdeal e))

/-- An element of `nonnegSubring R N` is idempotent if and only if its period-zero slice is
idempotent in `R[ker N]` and all strictly positive period coefficients vanish. -/
theorem isIdempotentElem_nonnegSubring_iff {e : nonnegSubring R N} :
    IsIdempotentElem e ↔
      IsIdempotentElem (periodZeroSlice e) ∧ e = ofPeriodKernel (periodZeroSlice e) :=
  ⟨fun he ↦ ⟨he.map periodZeroSlice, eq_ofPeriodKernel_periodZeroSlice_of_isIdempotentElem he⟩,
   fun ⟨he₀, heq⟩ ↦ heq ▸ he₀.map ofPeriodKernel⟩

/-- **Characteristic-free idempotent bijection**: `periodZeroSlice` and `ofPeriodKernel` restrict
to mutually inverse bijections between the idempotents of `nonnegSubring R N` and the idempotents
of `AddMonoidAlgebra R (AddMonoidHom.mker N)`. -/
def idempotentNonnegSubringEquiv :
    {e : nonnegSubring R N // IsIdempotentElem e} ≃
      {e₀ : AddMonoidAlgebra R (AddMonoidHom.mker N) // IsIdempotentElem e₀} where
  toFun e := ⟨periodZeroSlice e.val, e.property.map periodZeroSlice⟩
  invFun e₀ := ⟨ofPeriodKernel e₀.val, e₀.property.map ofPeriodKernel⟩
  left_inv e := Subtype.ext (eq_ofPeriodKernel_periodZeroSlice_of_isIdempotentElem e.property).symm
  right_inv e₀ := Subtype.ext (periodZeroSlice_ofPeriodKernel e₀.val)

/-- Evaluating `idempotentNonnegSubringEquiv e` yields `periodZeroSlice e.1`. -/
@[simp, grind =]
theorem coe_idempotentNonnegSubringEquiv_apply
    (e : {e : nonnegSubring R N // IsIdempotentElem e}) :
    (idempotentNonnegSubringEquiv e : AddMonoidAlgebra R (AddMonoidHom.mker N)) =
      periodZeroSlice e.val := by rfl

/-- Evaluating `(idempotentNonnegSubringEquiv).symm e₀` yields `ofPeriodKernel e₀.1`. -/
@[simp, grind =]
theorem coe_idempotentNonnegSubringEquiv_symm_apply
    (e₀ : {e₀ : AddMonoidAlgebra R (AddMonoidHom.mker N) // IsIdempotentElem e₀}) :
    ((idempotentNonnegSubringEquiv (R := R) (N := N)).symm e₀ : nonnegSubring R N) =
      ofPeriodKernel e₀.val := by rfl

/-- When `ker N = {0}`, every idempotent `e : nonnegSubring R N` equals the constant series
`constNonnegSubring (constantTermHom hN e)`. -/
theorem eq_constNonnegSubring_of_isIdempotentElem (hN : ∀ h : H, N h = 0 → h = 0)
    {e : nonnegSubring R N} (he : IsIdempotentElem e) :
    e = constNonnegSubring (constantTermHom hN e) :=
  (eq_ofPeriodKernel_periodZeroSlice_of_isIdempotentElem he).trans
    (ofPeriodKernel_periodZeroSlice_eq_constNonnegSubring hN e)

/-- When `ker N = {0}`, `constantTermHom hN` and `constNonnegSubring` restrict to mutually inverse
bijections between the idempotents of `nonnegSubring R N` and the idempotents of `R`. -/
def idempotentNonnegSubringConstEquiv (hN : ∀ h : H, N h = 0 → h = 0) :
    {e : nonnegSubring R N // IsIdempotentElem e} ≃ {r : R // IsIdempotentElem r} where
  toFun e := ⟨constantTermHom hN e.val, e.property.map (constantTermHom hN)⟩
  invFun r := ⟨constNonnegSubring r.val, r.property.map constNonnegSubring⟩
  left_inv e := Subtype.ext (eq_constNonnegSubring_of_isIdempotentElem hN e.property).symm
  right_inv r := Subtype.ext (constantTermHom_constNonnegSubring hN r.val)

/-- Unfolding characterization of `idempotentNonnegSubringConstEquiv hN e`. -/
theorem idempotentNonnegSubringConstEquiv_def (hN : ∀ h : H, N h = 0 → h = 0)
    (e : {e : nonnegSubring R N // IsIdempotentElem e}) :
    (idempotentNonnegSubringConstEquiv hN e).val = constantTermHom hN e.val := by rfl

/-- Evaluating `idempotentNonnegSubringConstEquiv hN e` yields `(e.1).coeff 0`. -/
@[simp, grind =]
theorem coe_idempotentNonnegSubringConstEquiv_apply (hN : ∀ h : H, N h = 0 → h = 0)
    (e : {e : nonnegSubring R N // IsIdempotentElem e}) :
    (idempotentNonnegSubringConstEquiv hN e : R) = (e.val : NovikovSeries R H N).coeff 0 := by
  rw [idempotentNonnegSubringConstEquiv_def, constantTermHom_apply]

/-- Evaluating `(idempotentNonnegSubringConstEquiv hN).symm r` yields `constNonnegSubring r.1`. -/
@[simp, grind =]
theorem coe_idempotentNonnegSubringConstEquiv_symm_apply (hN : ∀ h : H, N h = 0 → h = 0)
    (r : {r : R // IsIdempotentElem r}) :
    ((idempotentNonnegSubringConstEquiv (R := R) hN).symm r : nonnegSubring R N) =
      constNonnegSubring r.val := by rfl

end Idempotents

section DomainIdempotents

variable {R H : Type*} [Ring R] [AddMonoid H] [NoZeroDivisors (AddMonoidAlgebra R H)]
  {N : H →+ ℝ}

/-- Whenever the monoid algebra `R[H]` has no zero divisors, the only idempotents of the full
Novikov ring `NovikovSeries R H N` are `0` and `1`. -/
theorem isIdempotentElem_iff_eq_zero_or_eq_one {e : NovikovSeries R H N} :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one

end DomainIdempotents

/-! ### `n`-th roots of principal units and root extraction in Novikov fields -/

section PrincipalUnitRoots

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

private lemma isUnit_cast_nonnegSubring {n : ℕ} (hn : IsUnit (n : R)) :
    IsUnit (n : nonnegSubring R N) := by
  have hcast : (n : nonnegSubring R N) = constNonnegSubring (n : R) := by
    rw [_root_.map_natCast]
  rw [hcast]
  exact hn.map constNonnegSubring

private lemma eq_of_pow_eq_of_sub_mem_posIdeal {n : ℕ} (hn : IsUnit (n : R))
    {v₁ v₂ : nonnegSubring R N} (hpow : v₁ ^ n = v₂ ^ n)
    (hv₁ : v₁ - 1 ∈ posIdeal R N) (hv₂ : v₂ - 1 ∈ posIdeal R N) : v₁ = v₂ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (nonnegSubring R N) :=
      not_nontrivial_iff_subsingleton.1 (mt nontrivial_nonnegSubring_iff.1 (not_nontrivial R))
    exact Subsingleton.elim _ _
  have hsum_eq : (∑ j ∈ Finset.range n, v₁ ^ j * v₂ ^ (n - 1 - j)) * (v₁ - v₂) = 0 := by
    rw [geom_sum₂_mul, hpow, sub_self]
  have hslice_v₁ : periodZeroSlice v₁ = 1 := by
    have := periodZeroSlice_eq_zero_iff.2 hv₁
    rwa [_root_.map_sub, _root_.map_one, sub_eq_zero] at this
  have hslice_v₂ : periodZeroSlice v₂ = 1 := by
    have := periodZeroSlice_eq_zero_iff.2 hv₂
    rwa [_root_.map_sub, _root_.map_one, sub_eq_zero] at this
  have hunit : IsUnit (∑ j ∈ Finset.range n, v₁ ^ j * v₂ ^ (n - 1 - j)) := by
    apply isUnit_periodZeroSlice_iff.1
    rw [_root_.map_sum]
    have hsum1 :
        (∑ j ∈ Finset.range n, periodZeroSlice (v₁ ^ j * v₂ ^ (n - 1 - j))) =
          (n : AddMonoidAlgebra R (AddMonoidHom.mker N)) := by
      simp [hslice_v₁, hslice_v₂]
    rw [hsum1, ← _root_.map_natCast periodZeroSlice]
    exact (isUnit_cast_nonnegSubring hn).map periodZeroSlice
  exact sub_eq_zero.1 (hunit.mul_right_eq_zero.1 hsum_eq)

/-- **Unique `n`-th roots modulo positive period cutoffs**: if `IsUnit (n : R)`, `0 < C`, and
`w : nonnegSubring R N` satisfies `w - 1 ∈ periodIdeal R N C`, then there exists a unique
`v : nonnegSubring R N` satisfying `v ^ n = w` and `v - 1 ∈ periodIdeal R N C`. -/
theorem existsUnique_pow_eq_and_sub_one_mem_periodIdeal {n : ℕ} (hn : IsUnit (n : R))
    {C : ℝ} (hC : 0 < C) {w : nonnegSubring R N} (hw : w - 1 ∈ periodIdeal R N C) :
    ∃! v : nonnegSubring R N, v ^ n = w ∧ v - 1 ∈ periodIdeal R N C := by
  have hle : periodIdeal R N C ≤ posIdeal R N := periodIdeal_le_posIdeal hC
  obtain ⟨v, hpow, hvC⟩ := TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    hle (isUnit_cast_nonnegSubring hn) hw
  refine ⟨v, ⟨hpow, hvC⟩, fun v' ⟨hpow', hvC'⟩ ↦ ?_⟩
  exact eq_of_pow_eq_of_sub_mem_posIdeal hn (hpow'.trans hpow.symm) (hle hvC') (hle hvC)

/-- **Unique `n`-th roots of principal units**: if `IsUnit (n : R)`, every principal unit
`u : (posIdeal R N).principalUnitGroup` admits a unique `n`-th root
`v : (posIdeal R N).principalUnitGroup` satisfying `v ^ n = u`. -/
theorem existsUnique_principalUnit_pow_eq {n : ℕ} (hn : IsUnit (n : R))
    (u : (posIdeal R N).principalUnitGroup) :
    ∃! v : (posIdeal R N).principalUnitGroup, v ^ n = u := by
  obtain ⟨a, hpow, ha1⟩ := TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    (le_refl (posIdeal R N)) (isUnit_cast_nonnegSubring hn)
    (Ideal.mem_principalUnitGroup.1 u.property)
  have ha_eq : 1 - (1 - a) = a := sub_sub_cancel 1 a
  have ha_unit : IsUnit a :=
    ha_eq ▸ isUnit_one_sub_of_mem_posIdeal (by simpa using (posIdeal R N).neg_mem ha1)
  let v : (posIdeal R N).principalUnitGroup :=
    ⟨ha_unit.unit, Ideal.mem_principalUnitGroup.2 (by simpa using ha1)⟩
  refine ⟨v, Subtype.ext (Units.ext (by simpa [v] using hpow)), fun v' hv' ↦ ?_⟩
  have hv'_pow : ((v' : (nonnegSubring R N)ˣ) : nonnegSubring R N) ^ n = a ^ n := by
    have h1 := congrArg
      (fun x : (posIdeal R N).principalUnitGroup ↦
        ((x : (nonnegSubring R N)ˣ) : nonnegSubring R N))
      hv'
    simpa [hpow] using h1
  have hv'_eq : ((v' : (nonnegSubring R N)ˣ) : nonnegSubring R N) = a :=
    eq_of_pow_eq_of_sub_mem_posIdeal hn hv'_pow (Ideal.mem_principalUnitGroup.1 v'.property) ha1
  exact Subtype.ext (Units.ext (by simpa [v] using hv'_eq))

/-- The `n`-th power endomorphism `v ↦ v ^ n` on the commutative group
`(posIdeal R N).principalUnitGroup`. -/
def principalUnitPowHom (n : ℕ) :
    (posIdeal R N).principalUnitGroup →* (posIdeal R N).principalUnitGroup where
  toFun v := v ^ n
  map_one' := one_pow n
  map_mul' x y := mul_pow x y n

/-- Evaluating `principalUnitPowHom n` at `v` yields `v ^ n`. -/
@[simp, grind =]
theorem principalUnitPowHom_apply (n : ℕ) (v : (posIdeal R N).principalUnitGroup) :
    principalUnitPowHom n v = v ^ n := by rfl

/-- When `IsUnit (n : R)`, the `n`-th power map `v ↦ v ^ n` is a multiplicative group automorphism
of `(posIdeal R N).principalUnitGroup`. -/
def principalUnitPowMulEquiv {n : ℕ} (hn : IsUnit (n : R)) :
    (posIdeal R N).principalUnitGroup ≃* (posIdeal R N).principalUnitGroup :=
  MulEquiv.ofBijective (principalUnitPowHom n)
    ((Function.bijective_iff_existsUnique _).2 (existsUnique_principalUnit_pow_eq hn))

/-- Evaluating `principalUnitPowMulEquiv hn` at `v` yields `v ^ n`. -/
@[simp, grind =]
theorem principalUnitPowMulEquiv_apply {n : ℕ} (hn : IsUnit (n : R))
    (v : (posIdeal R N).principalUnitGroup) :
    principalUnitPowMulEquiv hn v = v ^ n := by rfl

/-- Raising `(principalUnitPowMulEquiv hn).symm u` to the `n`-th power recovers `u`. -/
@[simp]
theorem pow_principalUnitPowMulEquiv_symm {n : ℕ} (hn : IsUnit (n : R))
    (u : (posIdeal R N).principalUnitGroup) :
    ((principalUnitPowMulEquiv hn).symm u) ^ n = u :=
  (principalUnitPowMulEquiv hn).apply_symm_apply u

end PrincipalUnitRoots

section NovikovFieldRoots

variable {F H : Type*} [Field F] [IsAlgClosed F] [AddCommGroup H] {N : H →+ ℝ}

/-- **`n`-th root extraction in Novikov fields with `n`-divisible exponents**: over an
algebraically closed field `F`, if `N : H →+ ℝ` is injective on an abelian group `H`,
`(n : F) ≠ 0`, and every element of `H` is `n`-divisible (`∀ h : H, ∃ g : H, n • g = h`), then
every `a : NovikovSeries F H N` admits an `n`-th root `b : NovikovSeries F H N` (`b ^ n = a`). -/
theorem exists_pow_eq_of_isAlgClosed (hN : Function.Injective N) {n : ℕ} (hn : (n : F) ≠ 0)
    (hdiv : ∀ h : H, ∃ g : H, n • g = h) (a : NovikovSeries F H N) :
    ∃ b : NovikovSeries F H N, b ^ n = a := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hn (by simp [h0])
  by_cases ha : a = 0
  · subst ha
    exact ⟨0, zero_pow hn_pos.ne'⟩
  obtain ⟨h, r, c, hc, rfl⟩ := exists_single_mul_one_sub_of_injective hN ha
  obtain ⟨g, rfl⟩ := hdiv h
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (r : F) hn_pos
  have hu_mem : unitsOneSub hc ∈ (posIdeal F N).principalUnitGroup := by
    rw [Ideal.mem_principalUnitGroup, val_unitsOneSub, sub_sub_cancel_left]
    exact (posIdeal F N).neg_mem hc
  obtain ⟨v, hv, -⟩ := existsUnique_principalUnit_pow_eq (IsUnit.mk0 (n : F) hn)
    ⟨unitsOneSub hc, hu_mem⟩
  let b : NovikovSeries F H N :=
    single g s * (((v : (nonnegSubring F N)ˣ) : nonnegSubring F N) : NovikovSeries F H N)
  refine ⟨b, ?_⟩
  have hv_pow : (((v : (nonnegSubring F N)ˣ) : nonnegSubring F N) : NovikovSeries F H N) ^ n =
      1 - (c : NovikovSeries F H N) := by
    have hv1 := congrArg (fun x : (posIdeal F N).principalUnitGroup ↦
      (((x : (nonnegSubring F N)ˣ) : nonnegSubring F N) : NovikovSeries F H N)) hv
    simpa using hv1
  calc b ^ n
      = single g s ^ n *
          (((v : (nonnegSubring F N)ˣ) : nonnegSubring F N) : NovikovSeries F H N) ^ n :=
        mul_pow _ _ n
    _ = single (n • g) (r : F) * (1 - (c : NovikovSeries F H N)) := by
        rw [single_pow, hs, hv_pow]

end NovikovFieldRoots

/-! ### Nontrivial dense-period, mixed-characteristic, and Novikov-field witnesses -/

section Witnesses

/-- Over the dense-period Novikov subring `nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom` (whose
maximal ideal is idempotent and not adically Hausdorff), for the positive-period monomial
`t = single (1 / 3 : ℚ) 1`, the quadratic equation `a ^ 2 + a = t` admits a unique solution in
`posIdeal`, and this solution is nonzero and lies in
`periodIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom (1 / 3 : ℝ)`. -/
theorem existsUnique_sq_add_eq_single_rat_dense :
    ∃ t : nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom,
      (t : NovikovSeries ℚ ℚ (Rat.castHom ℝ).toAddMonoidHom) = single (1 / 3 : ℚ) 1 ∧
      (∃! a : nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom,
        a ^ 2 + a = t ∧ a ∈ posIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom) ∧
      ∃ a : nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom,
        a ≠ 0 ∧ a ^ 2 + a = t ∧
          a ∈ periodIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom (1 / 3 : ℝ) := by
  let Nℚ : ℚ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom
  let t : nonnegSubring ℚ Nℚ :=
    ⟨single (1 / 3 : ℚ) (1 : ℚ), single_mem_nonnegSubring (by norm_num [Nℚ]) 1⟩
  refine ⟨t, rfl, ?_⟩
  let f : (nonnegSubring ℚ Nℚ)[X] := X ^ 2 + X - C t
  have hC : (0 : ℝ) < 1 / 3 := by norm_num
  have ht_mem : t ∈ periodIdeal ℚ Nℚ (1 / 3 : ℝ) := by
    rw [mem_periodIdeal]
    simpa [Nℚ, t] using single_mem_periodFiltration (R := ℚ) (N := Nℚ) (1 / 3 : ℚ) 1
  have hf0 : f.eval 0 ∈ periodIdeal ℚ Nℚ (1 / 3 : ℝ) := by
    simpa [f] using (periodIdeal ℚ Nℚ (1 / 3 : ℝ)).neg_mem ht_mem
  have hu0 : IsUnit (f.derivative.eval 0) := by
    simp [f]
  obtain ⟨a, ⟨hroot, ha_per⟩, _⟩ :=
    existsUnique_isRoot_and_sub_mem_periodIdeal f hC hf0 hu0
  have ha_eq : a ^ 2 + a = t := by
    simpa [f, IsRoot, sub_eq_zero] using hroot
  obtain ⟨a', ⟨hroot', ha'_pos⟩, huniq'⟩ :=
    existsUnique_isRoot_and_sub_mem_posIdeal f
      (periodIdeal_le_posIdeal hC hf0)
      (isUnit_quotient_posIdeal_mk_iff.2 hu0)
  have hne : a ≠ 0 := by
    intro ha0
    have ht0 : t = 0 := by
      rw [← ha_eq, ha0]
      simp
    have hc := congrArg (fun x : nonnegSubring ℚ Nℚ ↦ x.val.coeff (1 / 3 : ℚ)) ht0
    have hcoeff : (single (1 / 3 : ℚ) (1 : ℚ) : NovikovSeries ℚ ℚ Nℚ).coeff (1 / 3 : ℚ) = 0 := hc
    rw [coeff_single_same] at hcoeff
    exact one_ne_zero hcoeff
  refine ⟨⟨a', ⟨by simpa [f, IsRoot, sub_eq_zero] using hroot', by simpa [Nℚ] using ha'_pos⟩,
      fun b ⟨hb_eq, hb_pos⟩ ↦ huniq' b ⟨by simp [f, IsRoot, hb_eq], by simpa [Nℚ] using hb_pos⟩⟩,
    ⟨a, hne, ha_eq, by simpa [Nℚ] using ha_per⟩⟩

/-- Over `ZMod 6` on `H = ℤ` with `N = Int.castAddHom ℝ`, the nonnegative Novikov subring contains
a nontrivial idempotent `e ∉ {0, 1}` (lifting `3 : ZMod 6`), while simultaneously every idempotent
in `nonnegSubring (ZMod 6) (Int.castAddHom ℝ)` is supported purely at period `0`. -/
theorem exists_nontrivial_idempotent_zmod_six :
    (∃ e : nonnegSubring (ZMod 6) (Int.castAddHom ℝ),
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) ∧
    ∀ e : nonnegSubring (ZMod 6) (Int.castAddHom ℝ), IsIdempotentElem e →
      e = constNonnegSubring
        (constantTermHom (fun _ hm ↦ (map_eq_zero_iff _ Int.cast_injective).1 hm) e) := by
  have hker : ∀ m : ℤ, Int.castAddHom ℝ m = 0 → m = 0 :=
    fun _ hm ↦ (map_eq_zero_iff _ Int.cast_injective).1 hm
  refine ⟨?_, fun e he ↦ eq_constNonnegSubring_of_isIdempotentElem hker he⟩
  have h3idem : IsIdempotentElem (3 : ZMod 6) := by
    change (3 : ZMod 6) * 3 = 3
    decide
  have h3ne0 : (3 : ZMod 6) ≠ 0 := by decide
  have h3ne1 : (3 : ZMod 6) ≠ 1 := by decide
  let e : nonnegSubring (ZMod 6) (Int.castAddHom ℝ) := constNonnegSubring (3 : ZMod 6)
  refine ⟨e, h3idem.map constNonnegSubring, ?_, ?_⟩
  · intro h0
    exact h3ne0 (constNonnegSubring_injective (h0.trans (_root_.map_zero _).symm))
  · intro h1
    exact h3ne1 (constNonnegSubring_injective (h1.trans (_root_.map_one _).symm))

/-- Over the algebraic closure `AlgebraicClosure ℚ` on the divisible dense group `ℚ` with
`N = (Rat.castHom ℝ).toAddMonoidHom`, the nonzero series `single (1 / 3 : ℚ) 1 + single (1 : ℚ) 1`
admits a nonzero square root in `NovikovSeries (AlgebraicClosure ℚ) ℚ N`. -/
theorem exists_sq_eq_single_algClosure_rat_dense :
    ∃ b : NovikovSeries (AlgebraicClosure ℚ) ℚ (Rat.castHom ℝ).toAddMonoidHom,
      b ≠ 0 ∧ b ^ 2 = single (1 / 3 : ℚ) 1 + single (1 : ℚ) 1 := by
  let Nℚ : ℚ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom
  have hinj : Function.Injective Nℚ := Rat.cast_injective
  have h2 : ((2 : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hdiv : ∀ h : ℚ, ∃ g : ℚ, (2 : ℕ) • g = h := fun h ↦ ⟨h / 2, by rw [two_nsmul]; ring⟩
  let a : NovikovSeries (AlgebraicClosure ℚ) ℚ Nℚ :=
    single (1 / 3 : ℚ) 1 + single (1 : ℚ) 1
  obtain ⟨b, hb⟩ := exists_pow_eq_of_isAlgClosed hinj h2 hdiv a
  refine ⟨b, fun hb0 ↦ ?_, hb⟩
  rw [hb0, zero_pow two_ne_zero] at hb
  have hc := congrArg (fun x ↦ x.coeff (1 / 3 : ℚ)) hb.symm
  have hne : (1 / 3 : ℚ) ≠ 1 := by norm_num
  rw [coeff_add, coeff_single_same, coeff_single_of_ne hne, add_zero, coeff_zero] at hc
  exact one_ne_zero hc

end Witnesses

end TauCeti.NovikovSeries
