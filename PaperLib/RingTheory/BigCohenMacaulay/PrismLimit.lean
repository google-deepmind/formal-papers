module

public import PaperLib.RingTheory.BigCohenMacaulay.PrismStages
public import PaperLib.RingTheory.BigCohenMacaulay.ResiduePerfection

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Tensor

/-!
# Prismatic Inverse Limit, Perfection, Completion, and Flatness Lifting

This module constructs the `ξ₀`-torsion-free inverse limit `prismLimitSubring` of the prismatic
stages, passes to its colimit perfection `ColimPerf` and `ξ₀`-adic completion
`principalCompletion`, and proves that faithful flatness lifts from `mod t` to `mod t ^ N`
for `t`-torsion-free rings.

## Main declarations

- `DirectSummand.prismLimit_regular_and_quotient`: regularity of `ξ₀` and quotient comparison
  for the prismatic inverse limit.
- `DirectSummand.principalCompletion_properties`: perfection, regularity, and completeness of the
  completed colimit perfection.
- `DirectSummand.faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one`: lifting faithful flatness
  from `mod t` to `mod t ^ N`.
-/

@[expose] public section

open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand

/-! ### Section 4: Inverse Limit `B`, Colimit Perfection `S₁`, and `ξ₀`-Adic Completion `S` -/

section PrismLimitAndPerfection

variable {p : ℕ} [Fact p.Prime] {S₀ : Type u} [CommRing S₀]

/-- Transition homomorphism `PrismStage ξ gLift (k + 1) →+* PrismStage ξ gLift k`. -/
noncomputable def prismStageStep (ξ gLift : WittVector p S₀) (k : ℕ) :
    PrismStage (p := p) ξ gLift (k + 1) →+* PrismStage (p := p) ξ gLift k :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp
      (MvPolynomial.map (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k))))))
    fun f hf ↦ by
      refine Submodule.span_induction (p := fun x _ ↦
          Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.factor
            (Ideal.span_singleton_le_span_singleton.mpr
              (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k)))) x) = 0)
        ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, map_mul, hb, mul_zero]) hf
      rintro _ ⟨n, rfl⟩
      rw [MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)

/-- The inverse limit ring `B := \varprojlim_k PrismStage ξ gLift k` as a subring of the product. -/
noncomputable def prismLimitSubring (ξ gLift : WittVector p S₀) :
    Subring (∀ k : ℕ, PrismStage (p := p) ξ gLift k) where
  carrier := { x | ∀ k : ℕ, prismStageStep (p := p) ξ gLift k (x (k + 1)) = x k }
  zero_mem' := fun k ↦ by simp
  one_mem' := fun k ↦ by simp
  add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
  neg_mem' := fun hx k ↦ by simp [hx k]
  mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]

/-- Canonical ring homomorphism `MvPolynomial ℕ S₀ →+* prismLimitSubring ξ gLift` killing every
`prismEqModP ξ gLift n`. -/
noncomputable def mvPolyToPrismLimit (ξ gLift : WittVector p S₀) :
    MvPolynomial ℕ S₀ →+* prismLimitSubring (p := p) ξ gLift where
  toFun f := ⟨fun k ↦ Ideal.Quotient.mk _ (MvPolynomial.map
      (Ideal.Quotient.mk (Ideal.span {(ξ.coeff 0) ^ k})) f), fun k ↦ by
    change Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.factor _)
      (MvPolynomial.map (Ideal.Quotient.mk _) f)) = _
    rw [MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp)
  map_mul' f g := Subtype.ext (funext fun _ ↦ by simp)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' f g := Subtype.ext (funext fun _ ↦ by simp)

@[simp]
lemma mvPolyToPrismLimit_prismEqModP (ξ gLift : WittVector p S₀) (n : ℕ) :
    mvPolyToPrismLimit (p := p) ξ gLift (prismEqModP (p := p) ξ gLift n) = 0 := by
  refine Subtype.ext (funext fun k ↦ ?_)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)

/-- Canonical ring homomorphism `S₀ →+* prismLimitSubring ξ gLift`. -/
noncomputable def baseToPrismLimit (ξ gLift : WittVector p S₀) :
    S₀ →+* prismLimitSubring (p := p) ξ gLift :=
  (mvPolyToPrismLimit (p := p) ξ gLift).comp MvPolynomial.C

@[simp]
lemma mvPolyToPrismLimit_C (ξ gLift : WittVector p S₀) (s : S₀) :
    mvPolyToPrismLimit (p := p) ξ gLift (MvPolynomial.C s) =
      baseToPrismLimit (p := p) ξ gLift s := rfl

/-- Projection `prismLimitSubring ξ gLift →+* PrismStage ξ gLift k`. -/
noncomputable def prismLimitProj (ξ gLift : WittVector p S₀) (k : ℕ) :
    prismLimitSubring (p := p) ξ gLift →+* PrismStage (p := p) ξ gLift k :=
  (Pi.evalRingHom (fun k ↦ PrismStage (p := p) ξ gLift k) k).comp
    (prismLimitSubring (p := p) ξ gLift).subtype

lemma prismStageStep_basisMap (ξ gLift : WittVector p S₀) (k : ℕ)
    (c : InfExp p →₀ (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ (k + 1)})) :
    prismStageStep (p := p) ξ gLift k (prismStageBasisMap (p := p) ξ gLift (k + 1) c) =
      prismStageBasisMap (p := p) ξ gLift k
        (c.mapRange (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k)))) (map_zero _)) := by
  let f := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k)))
  change prismStageStep (p := p) ξ gLift k (Finsupp.linearCombination _ _ c) =
    Finsupp.linearCombination _ _ (c.mapRange f (map_zero f))
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i ↦ zero_smul _ (Ideal.Quotient.mk _ (infMonomial i))),
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  · change prismStageStep (p := p) ξ gLift k (Ideal.Quotient.mk _ (MvPolynomial.C (c e))) =
      Ideal.Quotient.mk _ (MvPolynomial.C (f (c e)))
    simp [prismStageStep, f]
  · change prismStageStep (p := p) ξ gLift k (Ideal.Quotient.mk _ (MvPolynomial.monomial e.val 1)) =
      Ideal.Quotient.mk _ (MvPolynomial.monomial e.val 1)
    simp [prismStageStep, MvPolynomial.map_monomial]

/-- In `B := prismLimitSubring ξ gLift`, `ξ₀` is a nonzerodivisor, and
`B ⧸ (ξ₀ ^ k) ≃+* PrismStage ξ gLift k` via `prismLimitProj ξ gLift k`. -/
lemma prismLimit_regular_and_quotient [CharP S₀ p] {ξ : WittVector p S₀}
    (hξ : ξ.IsDistinguished) (hξ₀ : IsSMulRegular S₀ (ξ.coeff 0)) (gLift : WittVector p S₀) :
    IsSMulRegular (prismLimitSubring (p := p) ξ gLift)
      (baseToPrismLimit (p := p) ξ gLift (ξ.coeff 0)) ∧
    (∀ k : ℕ, Function.Surjective (prismLimitProj (p := p) ξ gLift k) ∧
      RingHom.ker (prismLimitProj (p := p) ξ gLift k) =
        Ideal.span {baseToPrismLimit (p := p) ξ gLift (ξ.coeff 0) ^ k}) := by
  let ξ₀ : S₀ := ξ.coeff 0
  let B := prismLimitSubring (p := p) ξ gLift
  let φ_e (k : ℕ) := LinearEquiv.ofBijective (prismStageBasisMap (p := p) ξ gLift k)
    (prismStageBasisMap_bijective (p := p) hξ hξ₀ gLift k)
  let fac {m n : ℕ} (h : m ≤ n) :
      (S₀ ⧸ Ideal.span {ξ₀ ^ n}) →+* (S₀ ⧸ Ideal.span {ξ₀ ^ m}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ξ₀ h))
  -- Compatibility of `φ_e` with `prismStageStep`
  have hcompat (k : ℕ) (x : B) :
      ((φ_e (k + 1)).symm (x.val (k + 1))).mapRange (fac (Nat.le_succ k)) (map_zero _) =
        (φ_e k).symm (x.val k) := by
    apply (φ_e k).injective
    rw [LinearEquiv.apply_symm_apply]
    change prismStageBasisMap (p := p) ξ gLift k _ = x.val k
    rw [← prismStageStep_basisMap]
    exact (congrArg (prismStageStep (p := p) ξ gLift k)
      ((φ_e (k + 1)).apply_symm_apply (x.val (k + 1)))).trans (x.property k)
  -- Compatibility for arbitrary `m ≤ n`
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (x : B),
      ((φ_e n).symm (x.val n)).mapRange (fac h) (map_zero _) = (φ_e m).symm (x.val m) := by
    intro m n h x
    induction h with
    | refl =>
      ext e
      simp only [Finsupp.mapRange_apply]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (((φ_e m).symm (x.val m)) e)
      rw [← hs]; rfl
    | @step n hmn ih =>
      rw [← ih, ← hcompat n x]
      ext e
      simp only [Finsupp.mapRange_apply]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (((φ_e (n + 1)).symm (x.val (n + 1))) e)
      rw [← hs]; rfl
  -- Helper: multiplication by `ξ₀ ^ k` on coordinates
  have hsmul_coord (k n : ℕ) (x : B) :
      (φ_e n).symm ((baseToPrismLimit (p := p) ξ gLift ξ₀ ^ k * x).val n) =
        (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) (ξ₀ ^ k)) • (φ_e n).symm (x.val n) := by
    apply (φ_e n).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply,
      Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply, Algebra.smul_def]
    congr 1
    dsimp only [baseToPrismLimit, mvPolyToPrismLimit]
    simp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.map_C]
    rw [← map_pow, ← map_pow, ← map_pow]
    rfl
  constructor
  · -- `IsSMulRegular B (baseToPrismLimit ξ gLift ξ₀)`
    intro x y hxy
    have hdiff : baseToPrismLimit (p := p) ξ gLift ξ₀ * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    refine Subtype.ext (funext fun k ↦ ?_)
    have h1 := hsmul_coord 1 (k + 1) (x - y)
    rw [pow_one, pow_one, hdiff, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero] at h1
    have hcoord0 : ∀ e : InfExp p,
        fac (Nat.le_succ k) (((φ_e (k + 1)).symm ((x - y).val (k + 1))) e) = 0 := by
      intro e
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (((φ_e (k + 1)).symm ((x - y).val (k + 1))) e)
      have he := congrArg (fun f : InfExp p →₀ _ ↦ f e) h1.symm
      rw [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, ← hs] at he
      change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (k + 1)}) ξ₀ *
        Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (k + 1)}) s = 0 at he
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at he
      obtain ⟨t, ht⟩ := he
      have hdvd : ξ₀ ^ k ∣ s :=
        ⟨t, hξ₀ (by simpa only [smul_eq_mul, pow_succ', mul_assoc] using ht)⟩
      rw [← hs]
      change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) s = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    have hzero : (φ_e k).symm ((x - y).val k) = 0 := by
      rw [← hcompat k (x - y)]
      ext e
      rw [Finsupp.mapRange_apply, hcoord0 e, FunLike.coe_zero, Pi.zero_apply]
    exact (φ_e k).symm.injective (by simpa using hzero)
  · -- For each `k`, surjectivity and kernel = `(ξ₀ ^ k)`
    intro k
    constructor
    · intro y
      let c := (φ_e k).symm y
      let lift_c : InfExp p →₀ S₀ :=
        Finsupp.onFinset c.support
          (fun e ↦ if e ∈ c.support then
            Classical.choose (Ideal.Quotient.mk_surjective (c e)) else 0)
          (fun e he ↦ by by_contra h; simp [h] at he)
      have hlift_mk : ∀ e, Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) (lift_c e) = c e := by
        intro e
        dsimp only [lift_c]
        rw [Finsupp.onFinset_apply]
        split_ifs with he
        · exact Classical.choose_spec (Ideal.Quotient.mk_surjective (c e))
        · rw [map_zero, (Finsupp.notMem_support_iff.mp he).symm]
      let x : B :=
        ⟨fun n ↦ prismStageBasisMap (p := p) ξ gLift n
            (lift_c.mapRange (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n})) (map_zero _)),
          fun n ↦ by
            rw [prismStageStep_basisMap]
            congr 1
            ext e
            simp only [Finsupp.mapRange_apply]
            rfl⟩
      refine ⟨x, ?_⟩
      change prismStageBasisMap (p := p) ξ gLift k _ = y
      have hce : lift_c.mapRange (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})) (map_zero _) = c := by
        ext e; simp [hlift_mk e]
      rw [hce]
      exact (φ_e k).apply_symm_apply y
    · apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        -- For each `n`, divide `((φ_e (n + k)).symm (x.1 (n + k))) e` by `ξ₀ ^ k`
        have hdiv : ∀ (n : ℕ) (e : InfExp p), ∃ s : S₀,
            Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s) =
              ((φ_e (n + k)).symm (x.val (n + k))) e := by
          intro n e
          obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (((φ_e (n + k)).symm (x.val (n + k))) e)
          have h0 : fac (Nat.le_add_left k n) (((φ_e (n + k)).symm (x.val (n + k))) e) = 0 := by
            have hc := congrArg (fun f : InfExp p →₀ _ ↦ f e) (hcompat_le (Nat.le_add_left k n) x)
            rw [Finsupp.mapRange_apply] at hc
            rw [hc, show x.val k = 0 from hx, map_zero, FunLike.coe_zero, Pi.zero_apply]
          rw [← ht] at h0
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) t = 0 at h0
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact ⟨s, by rw [← hs, ht]⟩
        -- Define `d_n : InfExp p →₀ (S₀ ⧸ (ξ₀ ^ n))`
        let d (n : ℕ) : InfExp p →₀ (S₀ ⧸ Ideal.span {ξ₀ ^ n}) :=
          Finsupp.onFinset ((φ_e (n + k)).symm (x.val (n + k))).support
            (fun e ↦ if e ∈ ((φ_e (n + k)).symm (x.val (n + k))).support then
              Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) (Classical.choose (hdiv n e)) else 0)
            (fun e he ↦ by by_contra h; simp [h] at he)
        have hd_spec (n : ℕ) (e : InfExp p) :
            ∃ s : S₀, Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) s = d n e ∧
              Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s) =
                ((φ_e (n + k)).symm (x.val (n + k))) e := by
          dsimp only [d]
          rw [Finsupp.onFinset_apply]
          split_ifs with he
          · exact ⟨Classical.choose (hdiv n e), rfl, Classical.choose_spec (hdiv n e)⟩
          · exact ⟨0, map_zero _,
              by rw [mul_zero, map_zero, (Finsupp.notMem_support_iff.mp he).symm]⟩
        -- Prove compatibility `d (n + 1) ↦ d n`
        have hd_compat (n : ℕ) :
            (d (n + 1)).mapRange (fac (Nat.le_succ n)) (map_zero _) = d n := by
          ext e
          rw [Finsupp.mapRange_apply]
          obtain ⟨s₁, hs₁_d, hs₁_x⟩ := hd_spec (n + 1) e
          obtain ⟨s₀, hs₀_d, hs₀_x⟩ := hd_spec n e
          rw [← hs₁_d, ← hs₀_d]
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) s₁ =
            Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) s₀
          have hstep := congrArg (fun f : InfExp p →₀ _ ↦ f e)
            (hcompat_le (show n + k ≤ (n + 1) + k by omega) x)
          rw [Finsupp.mapRange_apply, ← hs₁_x, ← hs₀_x] at hstep
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s₁) =
            Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s₀) at hstep
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hstep ⊢
          obtain ⟨t, ht⟩ := hstep
          refine ⟨t, ?_⟩
          have hpow : ξ₀ ^ (n + k) = ξ₀ ^ k * ξ₀ ^ n := by rw [add_comm, pow_add]
          rw [hpow, mul_assoc, ← mul_sub] at ht
          exact hξ₀.pow k (by simpa only [smul_eq_mul] using ht)
        let y : B := ⟨fun n ↦ prismStageBasisMap (p := p) ξ gLift n (d n), fun n ↦ by
          rw [prismStageStep_basisMap, hd_compat n]⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨y, ?_⟩
        refine Subtype.ext (funext fun n ↦ ?_)
        apply (φ_e n).symm.injective
        rw [hsmul_coord k n y]
        ext e
        rw [smul_apply, smul_eq_mul]
        have hyd : (φ_e n).symm (y.val n) = d n := (φ_e n).symm_apply_apply (d n)
        rw [hyd]
        obtain ⟨s, hs_d, hs_x⟩ := hd_spec n e
        rw [← hs_d, ← map_mul]
        have hstep := congrArg (fun f : InfExp p →₀ _ ↦ f e)
          (hcompat_le (Nat.le_add_right n k) x)
        rw [Finsupp.mapRange_apply, ← hs_x] at hstep
        exact hstep.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
        dsimp only [prismLimitProj, baseToPrismLimit, mvPolyToPrismLimit]
        simp only [RingHom.comp_apply, Subring.coe_subtype, Pi.evalRingHom_apply,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.map_C]
        rw [← map_pow, ← map_pow, ← map_pow]
        have h0 : Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) (ξ₀ ^ k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0, map_zero, map_zero]

/-! #### Colimit Perfection and `ξ₀`-Adic Completion -/

/-- Transition maps `F^[j - i] : B →+* B` for the colimit perfection of an `𝔽_p`-algebra `B`. -/
noncomputable def frobTrans {B : Type u} [CommRing B] [CharP B p] (i j : ℕ) (_ : i ≤ j) :
    B →+* B :=
  (frobenius B p).comp^[j - i] (RingHom.id B)

lemma frobTrans_apply {B : Type u} [CommRing B] [CharP B p] {i j : ℕ} (h : i ≤ j) (b : B) :
    frobTrans (p := p) i j h b = b ^ (p ^ (j - i)) := by
  have hgen : ∀ (k : ℕ) (x : B), ((frobenius B p).comp^[k] (RingHom.id B)) x = x ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', RingHom.comp_apply, ih, frobenius_def, pow_succ, pow_mul]
  exact hgen (j - i) b

instance instDirectedSystemFrobTrans {B : Type u} [CommRing B] [CharP B p] :
    DirectedSystem (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) where
  map_self i x := by rw [frobTrans_apply, Nat.sub_self, pow_zero, pow_one]
  map_map i j k hij hjk x := by
    rw [frobTrans_apply, frobTrans_apply, frobTrans_apply, ← pow_mul, ← pow_add, add_comm,
      Nat.sub_add_sub_cancel hjk hij]

section
variable (p)

/-- The colimit perfection `S₁ := \varinjlim_F B` of an `𝔽_p`-algebra `B`. -/
abbrev ColimPerf (B : Type u) [CommRing B] [CharP B p] : Type u :=
  Ring.DirectLimit (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h)

end

/-- Canonical ring homomorphism `B →+* ColimPerf p B`. -/
noncomputable def colimPerfOf {B : Type u} [CommRing B] [CharP B p] (n : ℕ) :
    B →+* ColimPerf p B :=
  Ring.DirectLimit.of (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) n

lemma colimPerf_perfectRing {B : Type u} [CommRing B] [CharP B p] [Nontrivial (ColimPerf p B)] :
    CharP (ColimPerf p B) p ∧ PerfectRing (ColimPerf p B) p := by
  have hchar : CharP (ColimPerf p B) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (colimPerfOf (p := p) (B := B) 0), CharP.cast_eq_zero B p, map_zero])
  refine ⟨hchar, ?_⟩
  have hbi : Function.Bijective (frobenius (ColimPerf p B) p) := by
    constructor
    · intro x y hxy
      obtain ⟨n, a, rfl⟩ := Ring.DirectLimit.exists_of x
      obtain ⟨m, b, rfl⟩ := Ring.DirectLimit.exists_of y
      let k := max n m
      have ha : colimPerfOf (p := p) n a =
          colimPerfOf (p := p) k (frobTrans (p := p) n k (le_max_left _ _) a) :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (le_max_left n m) a).symm
      have hb : colimPerfOf (p := p) m b =
          colimPerfOf (p := p) k (frobTrans (p := p) m k (le_max_right _ _) b) :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (le_max_right n m) b).symm
      change colimPerfOf (p := p) n a = colimPerfOf (p := p) m b
      rw [ha, hb]
      have hxy' : frobenius (ColimPerf p B) p
            (colimPerfOf (p := p) k (frobTrans (p := p) n k (le_max_left n m) a)) =
          frobenius (ColimPerf p B) p
            (colimPerfOf (p := p) k (frobTrans (p := p) m k (le_max_right n m) b)) := by
        rw [← ha, ← hb]; exact hxy
      set a' := frobTrans (p := p) n k (le_max_left n m) a
      set b' := frobTrans (p := p) m k (le_max_right n m) b
      have h0 : colimPerfOf (p := p) k ((a' - b') ^ p) = 0 := by
        rw [sub_pow_char, map_sub, map_pow, map_pow]
        exact sub_eq_zero.mpr hxy'
      obtain ⟨l, hkl, hl⟩ := Ring.DirectLimit.of.zero_exact h0
      rw [frobTrans_apply] at hl
      have hl' : frobTrans (p := p) k (l + 1) (by omega) (a' - b') = 0 := by
        rw [frobTrans_apply, show l + 1 - k = 1 + (l - k) by omega, pow_add, pow_one, pow_mul]
        exact hl
      have hsub : colimPerfOf (p := p) k (a' - b') = 0 := by
        change Ring.DirectLimit.of (fun _ : ℕ ↦ B)
          (fun i j h ↦ frobTrans (p := p) i j h) k (a' - b') = 0
        rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (show k ≤ l + 1 by omega) (a' - b'),
          hl', map_zero]
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    · intro x
      obtain ⟨n, a, rfl⟩ := Ring.DirectLimit.exists_of x
      refine ⟨colimPerfOf (p := p) (n + 1) a, ?_⟩
      rw [frobenius_def, ← map_pow]
      have hstep : a ^ p = frobTrans (p := p) n (n + 1) (Nat.le_succ n) a := by
        rw [frobTrans_apply, Nat.add_sub_cancel_left, pow_one]
      rw [hstep]
      exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
        (f := fun i j h ↦ frobTrans (p := p) i j h) (Nat.le_succ n) a
  exact ⟨hbi⟩

lemma colimPerf_regular {B : Type u} [CommRing B] [CharP B p] {t : B} (ht : IsSMulRegular B t) :
    IsSMulRegular (ColimPerf p B) (colimPerfOf (p := p) 0 t) := by
  intro x y hxy
  have h0 : colimPerfOf (p := p) 0 t * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa only [smul_eq_mul] using hxy
  suffices x - y = 0 from sub_eq_zero.mp this
  obtain ⟨n, b, hb⟩ := Ring.DirectLimit.exists_of (x - y)
  rw [← hb] at h0 ⊢
  have ht_n : colimPerfOf (p := p) 0 t = colimPerfOf (p := p) n (t ^ (p ^ n)) := by
    have := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
      (f := fun i j h ↦ frobTrans (p := p) i j h) (Nat.zero_le n) t
    rw [frobTrans_apply, Nat.sub_zero] at this
    exact this.symm
  rw [ht_n] at h0
  change colimPerfOf (p := p) n (t ^ (p ^ n)) * colimPerfOf (p := p) n b = 0 at h0
  rw [← map_mul] at h0
  obtain ⟨m, hnm, hm⟩ := Ring.DirectLimit.of.zero_exact h0
  rw [frobTrans_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hnm] at hm
  have hbm : b ^ (p ^ (m - n)) = 0 :=
    (ht.pow (p ^ m)) (by simpa only [smul_eq_mul, mul_zero] using hm)
  rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
    (f := fun i j h ↦ frobTrans (p := p) i j h) hnm b, frobTrans_apply, hbm, map_zero]

/-- The `t`-adic completion `\varprojlim_k (S₁ ⧸ (t ^ k))` as a subring of the product. -/
noncomputable def principalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    Subring (∀ k : ℕ, S₁ ⧸ Ideal.span {t ^ k}) where
  carrier := { x | ∀ k : ℕ, Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))) (x (k + 1)) = x k }
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
  neg_mem' := fun hx k ↦ by simp [hx k]
  mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]

/-- Canonical ring homomorphism `S₁ →+* principalCompletion t`. -/
noncomputable def toPrincipalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    S₁ →+* principalCompletion t where
  toFun s := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) s, fun _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)

/-- Projection `principalCompletion t →+* S₁ ⧸ (t ^ k)`. -/
noncomputable def principalCompletionProj {S₁ : Type u} [CommRing S₁] (t : S₁) (k : ℕ) :
    principalCompletion t →+* S₁ ⧸ Ideal.span {t ^ k} :=
  (Pi.evalRingHom (fun k ↦ S₁ ⧸ Ideal.span {t ^ k}) k).comp (principalCompletion t).subtype

/-- Properties of `S := principalCompletion t` for a perfect `𝔽_p`-algebra `S₁` with regular `t`:
`t`-regularity, `S ⧸ (t^k) ≃+* S₁ ⧸ (t^k)`, `IsAdicComplete (span {t}) S`, `CharP S p`, and
`PerfectRing S p`. -/
lemma principalCompletion_properties {S₁ : Type u} [CommRing S₁] [CharP S₁ p] [PerfectRing S₁ p]
    {t : S₁} (ht : IsSMulRegular S₁ t) [Nontrivial (S₁ ⧸ Ideal.span {t})] :
    let S := principalCompletion t
    let tS : S := toPrincipalCompletion t t
    Nontrivial S ∧ CharP S p ∧ PerfectRing S p ∧ IsSMulRegular S tS ∧
    IsAdicComplete (Ideal.span {tS}) S ∧
    (∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k}) := by
  dsimp only
  let S := principalCompletion t
  let tS : S := toPrincipalCompletion t t
  let fac {m n : ℕ} (h : m ≤ n) : (S₁ ⧸ Ideal.span {t ^ n}) →+* (S₁ ⧸ Ideal.span {t ^ m}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h))
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (x : S), fac h (x.val n) = x.val m := by
    intro m n h x
    induction h with
    | refl =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.val m)
      rw [← hs]; rfl
    | @step n hmn ih =>
      rw [← ih, ← x.property n]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
      rw [← hs]; rfl
  -- Surjectivity and kernel of `principalCompletionProj t k`
  have hproj : ∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k} := by
    intro k
    constructor
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨toPrincipalCompletion t s, rfl⟩
    · apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        have hdiv : ∀ n : ℕ, ∃ s : S₁,
            Ideal.Quotient.mk (Ideal.span {t ^ (n + k)}) (t ^ k * s) = x.val (n + k) := by
          intro n
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + k))
          have h0 : fac (Nat.le_add_left k n) (x.val (n + k)) = 0 := by
            rw [hcompat_le (Nat.le_add_left k n) x]; exact hx
          rw [← ha] at h0
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at h0
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact ⟨s, by rw [← hs, ha]⟩
        let y : S := ⟨fun n ↦ Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n)),
          fun n ↦ by
            change Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
            have hstep := hcompat_le (show n + k ≤ (n + 1) + k by omega) x
            rw [← Classical.choose_spec (hdiv (n + 1)), ← Classical.choose_spec (hdiv n)] at hstep
            change Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv n)) at hstep
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_singleton] at hstep ⊢
            obtain ⟨c, hc⟩ := hstep
            refine ⟨c, ?_⟩
            have hc' : t ^ k * (Classical.choose (hdiv (n + 1)) - Classical.choose (hdiv n)) =
                t ^ k * (t ^ n * c) := by
              rw [mul_sub, hc, ← mul_assoc, ← pow_add, add_comm]
            exact ht.pow k (by simpa only [smul_eq_mul] using hc')⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
        rw [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
        change x.val n = Ideal.Quotient.mk (Ideal.span {t ^ n}) t ^ k *
            Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
        rw [← map_pow, ← map_mul]
        have hstep := hcompat_le (Nat.le_add_right n k) x
        rw [← Classical.choose_spec (hdiv n)] at hstep
        exact hstep.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) t ^ k = 0
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  -- `Nontrivial S` and `CharP S p`
  have hnt : Nontrivial S := by
    have hsurj1 := (hproj 1).1
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t})
    have heq1 : Ideal.span {t ^ 1} = Ideal.span {t} := by rw [pow_one]
    obtain ⟨x, hx⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm a)
    obtain ⟨y, hy⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm b)
    exact ⟨⟨x, y, fun hxy ↦
      hab ((Ideal.quotEquivOfEq heq1.symm).injective (by rw [← hx, ← hy, hxy]))⟩⟩
  have hchar : CharP S p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (toPrincipalCompletion t), CharP.cast_eq_zero S₁ p, map_zero])
  -- `IsSMulRegular S tS`
  have hreg : IsSMulRegular S tS := by
    intro x y hxy
    have h0 : tS * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).val (k + 1))
    have h1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t * a) = 0 := by
      rw [map_mul, ha]
      exact congrArg (fun z : S ↦ z.val (k + 1)) h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have ha_dvd : t ^ k ∣ a := ⟨c, ht (by simpa only [smul_eq_mul, pow_succ', mul_assoc] using hc)⟩
    rw [← (x - y).property k, ← ha]
    change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)
  -- `PerfectRing S p`
  have hperf : PerfectRing S p := by
    have hdvd_pow_p : ∀ (k : ℕ) (a : S₁), t ^ (p * k) ∣ a ^ p → t ^ k ∣ a := by
      intro k a ha
      obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := surjective_frobenius S₁ p b
      rw [frobenius_def] at hc
      refine ⟨c, injective_frobenius S₁ p ?_⟩
      rw [frobenius_def, frobenius_def, mul_pow, ← pow_mul, mul_comm k p, hc, hb]
    have hbi : Function.Bijective (frobenius S p) := by
      constructor
      · intro x y hxy
        have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char]; exact sub_eq_zero.mpr hxy
        suffices x - y = 0 from sub_eq_zero.mp this
        refine Subtype.ext (funext fun k ↦ ?_)
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).val (p * k))
        have hap : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (a ^ p) = 0 := by
          rw [map_pow, ha]
          exact congrArg (fun z : S ↦ z.val (p * k)) h0
        have ha_dvd : t ^ k ∣ a :=
          hdvd_pow_p k a (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hap))
        rw [← hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) (x - y), ← ha]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)
      · intro x
        let yk (k : ℕ) : S₁ := Classical.choose (Ideal.Quotient.mk_surjective (x.val (p * k)))
        have hyk (k : ℕ) : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) = x.val (p * k) :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective (x.val (p * k)))
        let zk (k : ℕ) : S₁ := (_root_.frobeniusEquiv S₁ p).symm (yk k)
        have hzk_p (k : ℕ) : (zk k) ^ p = yk k := frobeniusEquiv_symm_pow_p S₁ p (yk k)
        let z : S := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k), fun k ↦ by
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k)
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine hdvd_pow_p k (zk (k + 1) - zk k) ?_
          rw [sub_pow_char, hzk_p, hzk_p]
          have hstep := hcompat_le (Nat.mul_le_mul_left p (Nat.le_succ k)) x
          rw [← hyk (k + 1), ← hyk k] at hstep
          change Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) at hstep
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hstep
          exact hstep⟩
        refine ⟨z, Subtype.ext (funext fun k ↦ ?_)⟩
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k) ^ p = x.val k
        rw [← map_pow, hzk_p]
        have hstep := hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) x
        rw [← hyk k] at hstep
        exact hstep
    exact ⟨hbi⟩
  -- `IsAdicComplete (Ideal.span {tS}) S`
  have hcomp : IsAdicComplete (Ideal.span {tS}) S := by
    have : IsHausdorff (Ideal.span {tS}) S := ⟨fun x hx ↦ by
      refine Subtype.ext (funext fun k ↦ ?_)
      have hk := hx k
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow] at hk
      rw [← (hproj k).2] at hk
      exact hk⟩
    have : IsPrecomplete (Ideal.span {tS}) S := ⟨fun f hf ↦ by
      let L : S := ⟨fun k ↦ (f k).val k, fun k ↦ by
        have hfk := hf (Nat.le_succ k)
        rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
          ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero] at hfk
        rw [(f (k + 1)).property k]
        exact hfk.symm⟩
      refine ⟨L, fun k ↦ ?_⟩
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
        ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero]
      rfl⟩
    exact {}
  exact ⟨hnt, hchar, hperf, hreg, hcomp, hproj⟩

end PrismLimitAndPerfection

/-! ### Section 5: Lifting Faithful Flatness from `mod p` to `mod p ^ N` -/

section LiftFaithfullyFlat

variable {p : ℕ} [Fact p.Prime]


/-- Helper (clean version without extra `Module R'`): `M ⊗[R] T ≃ₗ[R] M ⊗[R'] T'` proved directly
by constructing `bwd` using `TensorProduct.lift` on `M ⊗[R'] T'` with `R'`-action on `M ⊗[R] T`
via `M`. -/
private lemma tensorQuotMod_bijective {R R' T T' : Type u}
    [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
    [Algebra R R'] [Algebra R T] [Algebra T T'] [Algebra R' T'] [Algebra R T']
    [IsScalarTower R R' T'] [IsScalarTower R T T']
    (hqR : Function.Surjective (algebraMap R R'))
    (hqT : Function.Surjective (algebraMap T T'))
    (hkerT : RingHom.ker (algebraMap T T') = (RingHom.ker (algebraMap R R')).map (algebraMap R T))
    (M : Type u) [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M] :
    let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                dsimp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    Function.Bijective fwd := by
  dsimp only
  let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
            map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun r t ↦ by
              dsimp only [RingHom.id_apply]
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            TensorProduct.smul_tmul'] }
  -- Equip `M ⊗[R] T` with `Module R'` via `r' • (m ⊗ₜ t) := (r' • m) ⊗ₜ t`!
  let instModR' : Module R' (M ⊗[R] T) := TensorProduct.leftModule
  have hkill : ∀ (m : M) (x : T), x ∈ RingHom.ker (algebraMap T T') →
      ∀ y : T, m ⊗ₜ[R] (y * x) = 0 := by
    intro m x hx
    rw [hkerT] at hx
    refine Submodule.span_induction (p := fun z _ ↦ ∀ y : T, m ⊗ₜ[R] (y * z) = 0)
      ?_ (fun y ↦ by rw [mul_zero, TensorProduct.tmul_zero])
      (fun a b _ _ ha hb y ↦ by rw [mul_add, TensorProduct.tmul_add, ha y, hb y, add_zero])
      (fun a b _ hb y ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hb (y * a)) hx
    rintro _ ⟨r, hr, rfl⟩ y
    change algebraMap R R' r = 0 at hr
    rw [mul_comm y (algebraMap R T r), ← Algebra.smul_def, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← IsScalarTower.algebraMap_smul R' r m, hr, zero_smul,
      TensorProduct.zero_tmul]
  have hwell : ∀ (m : M) (t₁ t₂ : T), algebraMap T T' t₁ = algebraMap T T' t₂ →
      m ⊗ₜ[R] t₁ = m ⊗ₜ[R] t₂ := by
    intro m t₁ t₂ h12
    have hdiff : t₁ - t₂ ∈ RingHom.ker (algebraMap T T') := by
      rw [RingHom.mem_ker, map_sub, h12, sub_self]
    have h0 := hkill m (t₁ - t₂) hdiff 1
    rw [one_mul, TensorProduct.tmul_sub, sub_eq_zero] at h0
    exact h0
  let liftT (t' : T') : T := Classical.choose (hqT t')
  have hliftT (t' : T') : algebraMap T T' (liftT t') = t' := Classical.choose_spec (hqT t')
  let bwd : M ⊗[R'] T' →ₗ[R'] M ⊗[R] T :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t' ↦ m ⊗ₜ[R] liftT t'
            map_add' := fun t₁' t₂' ↦ by
              rw [← TensorProduct.tmul_add]
              exact hwell m _ _ (by rw [map_add, hliftT, hliftT, hliftT])
            map_smul' := fun r' t' ↦ by
              obtain ⟨r, rfl⟩ := hqR r'
              have h1 : m ⊗ₜ[R] liftT (algebraMap R R' r • t') = m ⊗ₜ[R] (r • liftT t') :=
                hwell m _ _ (by
                  rw [hliftT, Algebra.smul_def, Algebra.smul_def, map_mul,
                    ← IsScalarTower.algebraMap_apply R T T',
                    IsScalarTower.algebraMap_apply R R' T', hliftT])
              rw [h1, TensorProduct.tmul_smul]
              change (r • m) ⊗ₜ[R] liftT t' = (algebraMap R R' r • m) ⊗ₜ[R] liftT t'
              rw [IsScalarTower.algebraMap_smul] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t' ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r' m ↦ LinearMap.ext fun t' ↦ by
          change (r' • m) ⊗ₜ[R] liftT t' = r' • (m ⊗ₜ[R] liftT t')
          rfl }
  refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using TensorProduct.inductionOn with
    | tmul m t =>
      change m ⊗ₜ[R] liftT (algebraMap T T' t) = m ⊗ₜ[R] t
      exact hwell m _ _ (hliftT _)
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · induction y using TensorProduct.inductionOn with
    | tmul m t' =>
      change m ⊗ₜ[R'] algebraMap T T' (liftT t') = m ⊗ₜ[R'] t'
      rw [hliftT]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- **Lifting flatness from `mod t` to `mod t ^ N`**: if `A → A'` is a ring homomorphism between
`t`-torsion-free rings such that `A' ⧸ (t)` is flat over `A ⧸ (t)`, then `A' ⧸ (t ^ N)` is flat
over `A ⧸ (t ^ N)` for every `N : ℕ`. -/
lemma flat_mod_pow_of_flat_mod_one {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hflat1 : Module.Flat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.Flat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  induction N with
  | zero =>
    have h1 : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by
      rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr h1
    exact Module.Flat.iff_rTensor_injective'.mpr fun I ↦
      have : Subsingleton (I ⊗[A ⧸ Ideal.span {t ^ 0}]
          (A' ⧸ (Ideal.span {t ^ 0}).map (algebraMap A A'))) :=
        Module.subsingleton (A ⧸ Ideal.span {t ^ 0}) _
      Function.injective_of_subsingleton _
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one]
      exact hflat1
    -- Diagram chase for `0 → R₀ →[·t^k] R → R' → 0`
    let R := A ⧸ Ideal.span {t ^ (k + 1)}
    let R' := A ⧸ Ideal.span {t ^ k}
    let R₀ := A ⧸ Ideal.span {t}
    let T := A' ⧸ (Ideal.span {t ^ (k + 1)}).map (algebraMap A A')
    let T' := A' ⧸ (Ideal.span {t ^ k}).map (algebraMap A A')
    let T₀ := A' ⧸ (Ideal.span {t}).map (algebraMap A A')
    have hmap_span (m : ℕ) : (Ideal.span {t ^ m}).map (algebraMap A A') =
        Ideal.span {algebraMap A A' t ^ m} := by
      rw [Ideal.map_span, Set.image_singleton, map_pow]
    have hmap_span1 : (Ideal.span {t}).map (algebraMap A A') = Ideal.span {algebraMap A A' t} := by
      rw [Ideal.map_span, Set.image_singleton]
    let qR : R →+* R' := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k)))
    let qR₀ : R →+* R₀ := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k)))
    let qT : T →+* T' := Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))))
    let qT₀ : T →+* T₀ := Ideal.Quotient.factor
      (Ideal.map_mono
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k))))
    let _ : Algebra R R' := qR.toAlgebra
    let _ : Algebra R R₀ := qR₀.toAlgebra
    let _ : Algebra T T' := qT.toAlgebra
    let _ : Algebra T T₀ := qT₀.toAlgebra
    let _ : Algebra R T' := (qT.comp (algebraMap R T)).toAlgebra
    let _ : Algebra R T₀ := (qT₀.comp (algebraMap R T)).toAlgebra
    have _ : IsScalarTower R R' T' := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R R₀ T₀ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower R T T₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    -- Multiplication by `t ^ k` maps `R₀ →ₗ[R] R` and `T₀ →ₗ[R] T` injectively
    let mR : R₀ →ₗ[R] R :=
      { toFun := Quotient.lift
          (fun a : A ↦ Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {t} := (Ideal.span {t}).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (t ^ k * a) + Ideal.Quotient.mk _ (t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (t ^ k * (c * a)) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmR_inj : Function.Injective mR := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a) =
        Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = t * c := hAt.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, hab⟩)
    let mT : T₀ →ₗ[R] T :=
      { toFun := Quotient.lift (fun a : A' ↦ Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {algebraMap A A' t} := by
              rw [← hmap_span1]
              exact ((Ideal.span {t}).map (algebraMap A A')).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [hmap_span, ← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) +
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          dsimp only [RingHom.id_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' c * a)) =
            Ideal.Quotient.mk _ (algebraMap A A' c) *
              Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmT_inj : Function.Injective mT := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) =
        Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem, hmap_span,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = algebraMap A A' t * c := hA't.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (by rw [hmap_span1]; exact Ideal.mem_span_singleton.mpr ⟨c, hab⟩)
    -- Kernels of `qR, qR₀, qT, qT₀`
    have hker_qT : RingHom.ker (algebraMap T T') =
        (RingHom.ker (algebraMap R R')).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have htk : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k) ∈
            RingHom.ker (algebraMap R R') := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) htk
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ (t ^ k)) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' (t ^ k))
          rw [map_pow, ← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T',
          IsScalarTower.algebraMap_apply R R' T', RingHom.mem_ker.mp hr, map_zero]
    have hker_qT₀ : RingHom.ker (algebraMap T T₀) =
        (RingHom.ker (algebraMap R R₀)).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span1, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have ht1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) t ∈
            RingHom.ker (algebraMap R R₀) := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) ht1
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ t) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' t)
          rw [← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T₀,
          IsScalarTower.algebraMap_apply R R₀ T₀, RingHom.mem_ker.mp hr, map_zero]
    have hqR_surj : Function.Surjective (algebraMap R R') := Ideal.Quotient.factor_surjective _
    have hqR₀_surj : Function.Surjective (algebraMap R R₀) := Ideal.Quotient.factor_surjective _
    have hqT_surj : Function.Surjective (algebraMap T T') := Ideal.Quotient.factor_surjective _
    have hqT₀_surj : Function.Surjective (algebraMap T T₀) := Ideal.Quotient.factor_surjective _
    -- Prove `Module.Flat R T` via `Module.Flat.iff_rTensor_injective'`
    refine Module.Flat.iff_rTensor_injective'.mpr fun I ↦ ?_
    -- Build exact sequence `0 → J →[f] I →[g] I' → 0`
    let I' : Ideal R' := I.map qR
    let J : Ideal R₀ :=
      { carrier := { a : R₀ | mR a ∈ I }
        add_mem' := fun ha hb ↦ by change mR _ ∈ I; rw [map_add]; exact I.add_mem ha hb
        zero_mem' := by change mR 0 ∈ I; rw [map_zero]; exact I.zero_mem
        smul_mem' := fun r₀ a ha ↦ by
          obtain ⟨r, rfl⟩ := hqR₀_surj r₀
          change mR _ ∈ I
          rw [IsScalarTower.algebraMap_smul, map_smul]
          exact I.smul_mem r ha }
    let f : J →ₗ[R] I :=
      { toFun := fun a ↦ ⟨mR a.val, a.property⟩
        map_add' := fun a b ↦ Subtype.ext (map_add mR a.val b.val)
        map_smul' := fun r a ↦ Subtype.ext (map_smul mR r a.val) }
    let g : I →ₗ[R] I' :=
      { toFun := fun x ↦ ⟨qR x.val, Ideal.mem_map_of_mem qR x.property⟩
        map_add' := fun x y ↦ Subtype.ext (map_add qR x.val y.val)
        map_smul' := fun r x ↦ Subtype.ext (by
          change qR (r * x.val) = qR r * qR x.val; rw [map_mul]) }
    have hg_surj : Function.Surjective g := by
      intro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective qR hqR_surj).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hfg_exact : Function.Exact f g := by
      intro ⟨x, hx⟩
      constructor
      · intro hgx
        have hq0 : qR x = 0 := congrArg Subtype.val hgx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at hq0
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
        exact ⟨⟨Ideal.Quotient.mk (Ideal.span {t}) b, hx⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨a, ha⟩, heq⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hx_eq : x = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) :=
          (congrArg Subtype.val heq).symm
        apply Subtype.ext
        change qR x = 0
        rw [hx_eq]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (t ^ k * b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ (Ideal.subset_span rfl))
    have htexact : Function.Exact (f.rTensor T) (g.rTensor T) :=
      rTensor_exact T hfg_exact hg_surj
    -- Define the three vertical maps `α : J ⊗[R] T → T₀`, `φ : I ⊗[R] T → T`, `β : I' ⊗[R] T → T'`
    let φ : I ⊗[R] T →ₗ[R] T := (TensorProduct.lid R T).toLinearMap.comp (I.subtype.rTensor T)
    let ψJ : J ⊗[R] T →ₗ[R] J ⊗[R₀] T₀ :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R₀] algebraMap T T₀ t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T₀,
                  IsScalarTower.algebraMap_apply R R₀ T₀, ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let ψI' : I' ⊗[R] T →ₗ[R] I' ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let α : J ⊗[R] T →ₗ[R] T₀ :=
      (((TensorProduct.lid R₀ T₀).toLinearMap.comp (J.subtype.rTensor T₀)).restrictScalars R).comp
        ψJ
    let β : I' ⊗[R] T →ₗ[R] T' :=
      (((TensorProduct.lid R' T').toLinearMap.comp (I'.subtype.rTensor T')).restrictScalars R).comp
        ψI'
    have hα_inj : Function.Injective α := by
      have hψJ := (tensorQuotMod_bijective hqR₀_surj hqT₀_surj hker_qT₀ J).1
      have hflat0 := (Module.Flat.iff_rTensor_injective'.mp hflat1) J
      exact ((TensorProduct.lid R₀ T₀).injective.comp hflat0).comp hψJ
    have hβ_inj : Function.Injective β := by
      have hψI' := (tensorQuotMod_bijective hqR_surj hqT_surj hker_qT I').1
      have hflatk := (Module.Flat.iff_rTensor_injective'.mp ih) I'
      exact ((TensorProduct.lid R' T').injective.comp hflatk).comp hψI'
    -- Commutativity of the two squares
    have hsq1 : ∀ y : J ⊗[R] T, mT (α y) = φ (f.rTensor T y) := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.val
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.val = Ideal.Quotient.mk (Ideal.span {t}) b := hb.symm
        change mT (a.val • algebraMap T T₀ (Ideal.Quotient.mk _ c)) =
          mR a.val • Ideal.Quotient.mk _ c
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' b * c)) =
          Ideal.Quotient.mk _ (algebraMap A A' (t ^ k * b)) * Ideal.Quotient.mk _ c
        rw [← map_mul]
        congr 1
        rw [map_mul, map_pow, mul_assoc]
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    have hsq2 : ∀ z : I ⊗[R] T, qT (φ z) = β (g.rTensor T z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.val
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.val = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) b := hb.symm
        change qT (a.val • Ideal.Quotient.mk _ c) =
          qR a.val • qT (Ideal.Quotient.mk _ c)
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c) =
          Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c
        rw [map_mul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    -- 5-line diagram chase proving `φ` is injective, hence `I.subtype.rTensor T` is injective
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hβ0 : β (g.rTensor T z) = 0 := by rw [← hsq2, hz, map_zero]
      have hg0 : g.rTensor T z = 0 := hβ_inj (hβ0.trans (map_zero β).symm)
      obtain ⟨y, rfl⟩ := (htexact z).mp hg0
      have hm0 : mT (α y) = 0 := by rw [hsq1, hz]
      have hα0 : α y = 0 := hmT_inj (hm0.trans (map_zero mT).symm)
      have hy0 : y = 0 := hα_inj (hα0.trans (map_zero α).symm)
      rw [hy0, map_zero]
    exact fun x₁ x₂ h ↦
      hφ_inj (by dsimp only [φ]; rw [LinearMap.comp_apply, LinearMap.comp_apply, h])

/-- **Lifting faithful flatness from `mod t` to `mod t ^ N`**: under the same hypotheses, if
`A' ⧸ (t)` is faithfully flat over `A ⧸ (t)`, then `A' ⧸ (t ^ N)` is faithfully flat over
`A ⧸ (t ^ N)` for every `N : ℕ`. -/
theorem faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  have hflat := flat_mod_pow_of_flat_mod_one hAt hA't hff1.toFlat N
  rcases eq_or_ne N 0 with rfl | hN0
  · have htop : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr htop
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI ↦ ?_⟩
    exact (hI (Subsingleton.elim I ⊤)).elim
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI
  -- Since `t ^ N = 0` in `A ⧸ (t ^ N)`, `mk t ∈ m`
  have ht_mem : Ideal.Quotient.mk (Ideal.span {t ^ N}) t ∈ m := by
    apply hm_max.isPrime.mem_of_pow_mem N
    rw [← map_pow]
    have h0 : Ideal.Quotient.mk (Ideal.span {t ^ N}) (t ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0]
    exact m.zero_mem
  let qR : (A ⧸ Ideal.span {t ^ N}) →+* (A ⧸ Ideal.span {t}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0))
  let qT : (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) →+*
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A')) :=
    Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0)))
  let m₀ : Ideal (A ⧸ Ideal.span {t}) := m.map qR
  have hm₀_ne_top : m₀ ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective qR
      (Ideal.Quotient.factor_surjective _)] at htop
    obtain ⟨x, hxm, hx1⟩ := htop
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {t}) a = 1 at hx1
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {t})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx1
    obtain ⟨c, hc⟩ := hx1
    have h1 : (1 : A ⧸ Ideal.span {t ^ N}) =
        Ideal.Quotient.mk (Ideal.span {t ^ N}) a -
        Ideal.Quotient.mk (Ideal.span {t ^ N}) c * Ideal.Quotient.mk (Ideal.span {t ^ N}) t := by
      rw [← map_mul, ← map_sub, ← map_one (Ideal.Quotient.mk (Ideal.span {t ^ N}))]
      congr 1; linear_combination -hc
    have h1m : (1 : A ⧸ Ideal.span {t ^ N}) ∈ m := by
      rw [h1]; exact m.sub_mem hxm (m.mul_mem_left _ ht_mem)
    exact hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
  -- `I • ⊤ = ⊤` implies `m₀ • ⊤ = ⊤` in `A' ⧸ (t)`, contradicting `hff1`
  have h1_mem : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      I • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) := by rw [hIT]; trivial
  have h1_m : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      m • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) :=
    Submodule.smul_mono_left hIm h1_mem
  have hm₀_top : m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hqT_1 : qT 1 ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      refine Submodule.smul_induction_on
        (p := fun z ↦ qT z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))))
        h1_m (fun r hr z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm : qT (r • z) = qR r • qT z := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b) =
          Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b
        rw [map_mul]; rfl
      rw [hcomm]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem qR hr) trivial
    rw [map_one] at hqT_1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmul_mem : ∀ z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))),
        Ideal.Quotient.mk _ b * z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      intro z hz
      refine Submodule.smul_induction_on hz
        (fun r₀ hr₀ w _ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r₀ w, mul_left_comm, ← Algebra.smul_def r₀ (Ideal.Quotient.mk _ b * w)]
      exact Submodule.smul_mem_smul hr₀ trivial
    simpa only [mul_one] using hmul_mem 1 hqT_1
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mp hff1).2 m₀ hm₀_ne_top hm₀_top

end LiftFaithfullyFlat

end DirectSummand
