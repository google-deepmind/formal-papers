module

public import TauCeti.Algebra.Order.Ring.Ordering.Map
public import TauCeti.FieldTheory.RealClosure.Basic

/-!
# Commutative Ring Orderings, Abstract Positivstellensatz, and Quadratic Modules

This module extends `TauCeti`'s field preordering extension theory to arbitrary commutative rings,
proves the abstract Krivine–Stengle Positivstellensatz and real-closed separation theorem over
`[CommRing R]`, and develops quadratic modules, support ideals, and preordering closures.

## Main declarations

- `Ideal.quotientToFractionRing`, `Ideal.ker_quotientToFractionRing`: canonical ring homomorphism
  `R →+* FractionRing (R ⧸ I)` and its kernel.
- `Subsemiring.exists_le_isOrdering_disjoint_supportIdeal`,
  `Subsemiring.IsPreordering.exists_le_isOrdering_commRing`: monoid-disjoint Zorn–Krull ordering
  extension and preordering extension over arbitrary commutative rings via `FractionRing (R ⧸ I)`.
- `Subsemiring.forall_not_isOrdering_iff_neg_one_mem`,
  `Subsemiring.forall_mem_supportIdeal_iff_exists_neg_even_pow_mem`,
  `Subsemiring.forall_mem_and_notMem_supportIdeal_iff`,
  `Subsemiring.forall_mem_of_isOrdering_iff`,
  `Subsemiring.IsOrdering.exists_ordered_fractionRing`,
  `Subsemiring.IsOrdering.exists_realClosed_ringHom`,
  `Subsemiring.exists_realClosed_ringHom_of_forall_neg_even_pow_notMem`: abstract Krivine–Stengle
  Real Nullstellensatz, Strict and Nonnegative Positivstellensätze, and real-closed separation.
- `AddSubmonoid.IsQuadraticModule`, `AddSubmonoid.quadraticModuleClosure`,
  `AddSubmonoid.IsQuadraticModule.supportIdeal`, `Subsemiring.preorderingClosure`: quadratic
  modules, generated quadratic modules and preorderings, and the `Submonoid.closure` product bridge.

## References

* R. Ben Taher, K. Schmüdgen, E. H. Zerouali, *The Quaternionic Moment Problem*,
  arXiv:2608.00188 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

/-- Canonical ring homomorphism `R →+* FractionRing (R ⧸ I)` composing `Ideal.Quotient.mk I` with
`algebraMap (R ⧸ I) (FractionRing (R ⧸ I))`. -/
noncomputable def quotientToFractionRing (I : Ideal R) : R →+* FractionRing (R ⧸ I) :=
  (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)

/-- Explicit definitional formula for `Ideal.quotientToFractionRing`. -/
theorem quotientToFractionRing_def (I : Ideal R) :
    I.quotientToFractionRing =
      (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I) := rfl

/-- Evaluation formula for `Ideal.quotientToFractionRing`. -/
@[simp, grind =] theorem quotientToFractionRing_apply (I : Ideal R) (r : R) :
    I.quotientToFractionRing r =
      algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) (Ideal.Quotient.mk I r) :=
  rfl

/-- The kernel of `Ideal.quotientToFractionRing I` equals `I`. -/
@[simp] theorem ker_quotientToFractionRing (I : Ideal R) :
    RingHom.ker I.quotientToFractionRing = I := by
  ext x
  rw [RingHom.mem_ker, quotientToFractionRing_apply,
    (IsFractionRing.injective (R ⧸ I) (FractionRing (R ⧸ I))).eq_iff' (map_zero _),
    Ideal.Quotient.eq_zero_iff_mem]

end Ideal

namespace Subsemiring

section LocalizedCone

variable {R : Type u} [CommRing R]

private noncomputable def localizedCone (T : Subsemiring R) (hT : .sumSq R ≤ T) (I : Ideal R)
    [I.IsPrime] : Subsemiring (FractionRing (R ⧸ I)) where
  carrier := {z | ∃ s ∉ I, ∃ t ∈ T, I.quotientToFractionRing s ^ 2 * z = I.quotientToFractionRing t}
  zero_mem' := ⟨1, fun h1 ↦ ‹I.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one),
    0, T.zero_mem, by simp⟩
  one_mem' := ⟨1, fun h1 ↦ ‹I.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one),
    1, T.one_mem, by simp⟩
  add_mem' {z₁ z₂} := by
    rintro ⟨s₁, hs₁, t₁, ht₁, hz₁⟩ ⟨s₂, hs₂, t₂, ht₂, hz₂⟩
    have hs₁_sq : s₁ ^ 2 ∈ T := hT (mem_sumSq.mpr (IsSquare.sq s₁).isSumSq)
    have hs₂_sq : s₂ ^ 2 ∈ T := hT (mem_sumSq.mpr (IsSquare.sq s₂).isSumSq)
    refine ⟨s₁ * s₂, fun h ↦ (‹I.IsPrime›.mem_or_mem h).elim hs₁ hs₂, s₂ ^ 2 * t₁ + s₁ ^ 2 * t₂,
      T.add_mem (T.mul_mem hs₂_sq ht₁) (T.mul_mem hs₁_sq ht₂), ?_⟩
    simp only [map_add, map_mul, map_pow]
    linear_combination I.quotientToFractionRing s₂ ^ 2 * hz₁ +
      I.quotientToFractionRing s₁ ^ 2 * hz₂
  mul_mem' {z₁ z₂} := by
    rintro ⟨s₁, hs₁, t₁, ht₁, hz₁⟩ ⟨s₂, hs₂, t₂, ht₂, hz₂⟩
    refine ⟨s₁ * s₂, fun h ↦ (‹I.IsPrime›.mem_or_mem h).elim hs₁ hs₂, t₁ * t₂,
      T.mul_mem ht₁ ht₂, ?_⟩
    simp only [map_mul]
    linear_combination (I.quotientToFractionRing s₂ ^ 2 * z₂) * hz₁ +
      I.quotientToFractionRing t₁ * hz₂

private theorem exists_quotientToFractionRing_mul_eq (I : Ideal R) [I.IsPrime]
    (z : FractionRing (R ⧸ I)) :
    ∃ r : R, ∃ s ∉ I, I.quotientToFractionRing s * z = I.quotientToFractionRing r := by
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R ⧸ I) z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hsI : s ∉ I :=
    fun hs ↦ nonZeroDivisors.ne_zero hb_mem (Ideal.Quotient.eq_zero_iff_mem.mpr hs)
  have hφs : I.quotientToFractionRing s ≠ 0 := fun h0 ↦
    hsI (Ideal.ker_quotientToFractionRing I ▸ RingHom.mem_ker.mpr h0)
  rw [← Ideal.quotientToFractionRing_apply, ← Ideal.quotientToFractionRing_apply] at hab
  exact ⟨r, s, hsI, by rw [← hab, mul_div_cancel₀ _ hφs]⟩

private theorem mem_localizedCone_of_isSquare {T : Subsemiring R} (hT : .sumSq R ≤ T)
    (I : Ideal R) [I.IsPrime] {z : FractionRing (R ⧸ I)} (hz : IsSquare z) :
    z ∈ localizedCone T hT I := by
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨r, s, hsI, hmul⟩ := exists_quotientToFractionRing_mul_eq I y
  refine ⟨s, hsI, r ^ 2, hT (mem_sumSq.mpr (IsSquare.sq r).isSumSq), ?_⟩
  rw [map_pow]
  linear_combination (I.quotientToFractionRing s * y + I.quotientToFractionRing r) * hmul

private theorem le_comap_localizedCone {T : Subsemiring R} (hT : .sumSq R ≤ T) (I : Ideal R)
    [I.IsPrime] : T ≤ (localizedCone T hT I).comap I.quotientToFractionRing :=
  fun t ht ↦ ⟨1, fun h1 ↦ ‹I.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one),
    t, ht, by simp⟩

/-- **Monoid-Disjoint Ordering Extension Theorem**: let `T` be a subsemiring of a commutative ring
`R` containing all sums of squares, and let `M` be a multiplicative submonoid contained in `T` such
that `-m ∉ T` for every `m ∈ M`. Then there exists a ring ordering `P` on `R` extending `T` whose
prime support ideal is disjoint from `M`. -/
theorem exists_le_isOrdering_disjoint_supportIdeal {T : Subsemiring R} (hT : .sumSq R ≤ T)
    {M : Submonoid R} (hMT : (M : Set R) ⊆ T) (hM : ∀ m ∈ M, -m ∉ T) :
    ∃ (P : Subsemiring R) (hP : P.IsOrdering),
      T ≤ P ∧ Disjoint (M : Set R) (P.supportIdeal hP.isSpanning : Set R) := by
  let S : Submonoid R :=
    { carrier := {x : R | ∃ m ∈ M, ∃ t ∈ T, x = m + t}
      one_mem' := ⟨1, M.one_mem, 0, T.zero_mem, by simp⟩
      mul_mem' := by
        rintro x y ⟨m₁, hm₁, t₁, ht₁, rfl⟩ ⟨m₂, hm₂, t₂, ht₂, rfl⟩
        exact ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, m₁ * t₂ + t₁ * m₂ + t₁ * t₂,
          T.add_mem (T.add_mem (T.mul_mem (hMT hm₁) ht₂) (T.mul_mem ht₁ (hMT hm₂)))
            (T.mul_mem ht₁ ht₂), by ring⟩ }
  have hdisj_bot : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨m, hm, t, ht, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_bot] at hx
    exact hM m hm (by rw [show -m = t by linear_combination -hx]; exact ht)
  obtain ⟨I, -, hmax⟩ := zorn_le_nonempty₀ {J : Ideal R | Disjoint (J : Set R) (S : Set R)}
    (fun c hc hc_chain y hy ↦ by
      have _ : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨sSup c, Set.disjoint_left.mpr fun x hxI hxS ↦ ?_, fun _ hz ↦ le_sSup hz⟩
      obtain ⟨J, hJ⟩ := (Submodule.mem_iSup_of_directed _ hc_chain.directed).mp
        (sSup_eq_iSup' c ▸ hxI)
      exact Set.disjoint_left.mp (hc J.property) hJ hxS) ⊥ hdisj_bot
  have _ : I.IsPrime :=
    Ideal.isPrime_of_maximally_disjoint I S hmax.prop fun _ ↦ hmax.not_prop_of_gt
  have hpre : (localizedCone T hT I).IsPreordering :=
    { mem_of_isSquare := mem_localizedCone_of_isSquare hT I
      neg_one_notMem := by
        rintro ⟨s, hsI, t, ht, heq⟩
        have hker : s ^ 2 + t ∈ I := by
          rw [← Ideal.ker_quotientToFractionRing I, RingHom.mem_ker, map_add, map_pow]
          linear_combination -heq
        have hnot_disj : ¬ Disjoint ((I ⊔ Ideal.span {s} : Ideal R) : Set R) (S : Set R) :=
          hmax.not_prop_of_gt (Submodule.lt_sup_iff_notMem.mpr hsI)
        rw [Set.not_disjoint_iff] at hnot_disj
        obtain ⟨x, hx_sup, m, hm, t₀, ht₀, rfl⟩ := hnot_disj
        rw [SetLike.mem_coe, Submodule.mem_sup] at hx_sup
        obtain ⟨i, hi, y, hy, hir⟩ := hx_sup
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
        have hsq_mod : (m + t₀) ^ 2 - r ^ 2 * s ^ 2 ∈ I := by
          have hrew : (m + t₀) ^ 2 - r ^ 2 * s ^ 2 = i * (2 * (m + t₀) - i) := by
            linear_combination -(m + t₀ - i + s * r) * hir
          exact hrew ▸ I.mul_mem_right _ hi
        have hmemI : (m + t₀) ^ 2 + r ^ 2 * t ∈ I :=
          (show (m + t₀) ^ 2 + r ^ 2 * t =
            ((m + t₀) ^ 2 - r ^ 2 * s ^ 2) + r ^ 2 * (s ^ 2 + t) by ring) ▸
            I.add_mem hsq_mod (I.mul_mem_left _ hker)
        obtain ⟨m', hm', t', ht', hmt'⟩ := S.mul_mem ⟨m, hm, t₀, ht₀, rfl⟩ ⟨m, hm, t₀, ht₀, rfl⟩
        have hmemS : (m + t₀) ^ 2 + r ^ 2 * t ∈ S :=
          ⟨m', hm', t' + r ^ 2 * t,
            T.add_mem ht' (T.mul_mem (hT (mem_sumSq.mpr (IsSquare.sq r).isSumSq)) ht),
            by rw [sq, hmt', add_assoc]⟩
        exact Set.disjoint_left.mp hmax.prop hmemI hmemS }
  obtain ⟨Q, hLQ, hQ⟩ := hpre.exists_le_isOrdering
  let P : Subsemiring R := Q.comap I.quotientToFractionRing
  have hP : P.IsOrdering := hQ.comap I.quotientToFractionRing
  have hsupp_Q : Q.supportIdeal hQ.isSpanning = ⊥ := by
    refine le_antisymm (fun z hz ↦ ?_) bot_le
    rw [mem_supportIdeal, mem_support] at hz
    exact Ideal.mem_bot.mpr (hQ.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hz.1 hz.2)
  have hsupp_P : P.supportIdeal hP.isSpanning = I := by
    rw [supportIdeal_comap Q hQ.isSpanning I.quotientToFractionRing, hsupp_Q,
      ← RingHom.ker_eq_comap_bot, Ideal.ker_quotientToFractionRing]
  refine ⟨P, hP, fun x hx ↦ hLQ (le_comap_localizedCone hT I hx), ?_⟩
  rw [hsupp_P, Set.disjoint_left]
  exact fun m hm hmI ↦ Set.disjoint_left.mp hmax.prop hmI ⟨m, hm, 0, T.zero_mem, by simp⟩

/-- Every ring preordering on an arbitrary commutative ring extends to a ring ordering. -/
theorem IsPreordering.exists_le_isOrdering_commRing {T : Subsemiring R} (hT : T.IsPreordering) :
    ∃ P : Subsemiring R, T ≤ P ∧ P.IsOrdering := by
  obtain ⟨P, hP, hTP, -⟩ := exists_le_isOrdering_disjoint_supportIdeal hT.sumSq_le
    (M := ⊥) (by rintro _ ⟨rfl⟩; exact T.one_mem) (by rintro _ ⟨rfl⟩; exact hT.neg_one_notMem)
  exact ⟨P, hTP, hP⟩

/-- **Empty Real Spectrum Criterion**: for a subsemiring `T` containing all sums of squares, no
ring ordering contains `T` if and only if `-1 ∈ T`. -/
theorem forall_not_isOrdering_iff_neg_one_mem {T : Subsemiring R} (hT : .sumSq R ≤ T) :
    (∀ P : Subsemiring R, T ≤ P → ¬ P.IsOrdering) ↔ -1 ∈ T := by
  refine ⟨fun h ↦ ?_, fun hneg P hTP hP ↦ hP.isPreordering.neg_one_notMem (hTP hneg)⟩
  by_contra hneg
  obtain ⟨P, hTP, hP⟩ := (IsPreordering.of_sumSq_le hT hneg).exists_le_isOrdering_commRing
  exact h P hTP hP

/-- **Abstract Real Nullstellensatz**: for `T : Subsemiring R` with `.sumSq R ≤ T`, an element
`f : R` lies in the support ideal of every ordering containing `T` if and only if
`-(f ^ (2 * k)) ∈ T` for some `k : ℕ`. -/
theorem forall_mem_supportIdeal_iff_exists_neg_even_pow_mem {T : Subsemiring R}
    (hT : .sumSq R ≤ T) (f : R) :
    (∀ (P : Subsemiring R) (hP : P.IsOrdering), T ≤ P → f ∈ P.supportIdeal hP.isSpanning) ↔
      ∃ k : ℕ, -(f ^ (2 * k)) ∈ T := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ P hP hTP ↦ ?_⟩
  · by_contra! hnot
    let M : Submonoid R := Submonoid.powers (f ^ 2)
    have hMT : (M : Set R) ⊆ T := by
      rintro _ ⟨k, rfl⟩
      exact T.pow_mem (hT (mem_sumSq.mpr (IsSquare.sq f).isSumSq)) k
    have hM : ∀ m ∈ M, -m ∉ T := by rintro _ ⟨k, rfl⟩; simpa [← pow_mul] using hnot k
    obtain ⟨P, hP, hTP, hdisj⟩ := exists_le_isOrdering_disjoint_supportIdeal hT hMT hM
    have hf : f ∈ P.supportIdeal hP.isSpanning := h P hP hTP
    exact Set.disjoint_left.mp hdisj (Submonoid.mem_powers (f ^ 2))
      (sq f ▸ (P.supportIdeal hP.isSpanning).mul_mem_left f hf)
  · have hpow : f ^ (2 * k) ∈ P.supportIdeal hP.isSpanning := by
      rw [mem_supportIdeal, mem_support]
      exact ⟨pow_mul' f 2 k ▸ hP.isPreordering.pow_two_mem (f ^ k), hTP hk⟩
    exact hP.isPrime_supportIdeal.mem_of_pow_mem (2 * k) hpow

/-- **Abstract Strict Positivstellensatz**: for `T : Subsemiring R` with `.sumSq R ≤ T`, `f` is
strictly positive in every ordering containing `T` if and only if `t₂ * f = 1 + t₁` for some
`t₁, t₂ ∈ T`. -/
theorem forall_mem_and_notMem_supportIdeal_iff {T : Subsemiring R} (hT : .sumSq R ≤ T) (f : R) :
    (∀ (P : Subsemiring R) (hP : P.IsOrdering),
      T ≤ P → f ∈ P ∧ f ∉ P.supportIdeal hP.isSpanning) ↔
      ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = 1 + t₁ := by
  by_cases hneg1 : -1 ∈ T
  · exact ⟨fun _ ↦ ⟨-1, hneg1, 0, T.zero_mem, by ring⟩, fun _ P hP hTP ↦
      False.elim (hP.isPreordering.neg_one_notMem (hTP hneg1))⟩
  · have hT' : T.IsPreordering := IsPreordering.of_sumSq_le hT hneg1
    have hsum : .sumSq R ≤ hT'.adjoin (-f) := hT.trans (hT'.le_adjoin (-f))
    have hequiv : (∀ (P : Subsemiring R) (hP : P.IsOrdering),
        T ≤ P → f ∈ P ∧ f ∉ P.supportIdeal hP.isSpanning) ↔
        ∀ P : Subsemiring R, hT'.adjoin (-f) ≤ P → ¬ P.IsOrdering := by
      refine ⟨fun h P hle hP ↦ ?_, fun h P hP hTP ↦ ?_⟩
      · obtain ⟨hTP, hnf⟩ := (hT'.adjoin_le_iff (-f)).mp hle
        obtain ⟨hfP, hnot⟩ := h P hP hTP
        exact hnot ((mem_supportIdeal hP.isSpanning).mpr (mem_support.mpr ⟨hfP, hnf⟩))
      · have hnf : -f ∉ P := fun hnf ↦ h P ((hT'.adjoin_le_iff (-f)).mpr ⟨hTP, hnf⟩) hP
        exact ⟨(isSpanning_def.mp hP.isSpanning f).resolve_right hnf,
          fun hs ↦ hnf (mem_support.mp ((mem_supportIdeal hP.isSpanning).mp hs)).2⟩
    rw [hequiv, forall_not_isOrdering_iff_neg_one_mem hsum, hT'.mem_adjoin]
    exact ⟨fun ⟨t₁, ht₁, t₂, ht₂, heq⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, by linear_combination heq⟩,
      fun ⟨t₁, ht₁, t₂, ht₂, heq⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, by linear_combination heq⟩⟩

/-- **Abstract Nonnegative Positivstellensatz**: for `T : Subsemiring R` with `.sumSq R ≤ T`,
`f ∈ P` for every ordering `P` containing `T` if and only if `t₂ * f = f ^ (2 * k) + t₁` for some
`k : ℕ` and `t₁, t₂ ∈ T`. -/
theorem forall_mem_of_isOrdering_iff {T : Subsemiring R} (hT : .sumSq R ≤ T) (f : R) :
    (∀ P : Subsemiring R, P.IsOrdering → T ≤ P → f ∈ P) ↔
      ∃ k : ℕ, ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = f ^ (2 * k) + t₁ := by
  by_cases hneg1 : -1 ∈ T
  · exact ⟨fun _ ↦ ⟨0, -1, hneg1, 0, T.zero_mem, by ring⟩, fun _ P hP hTP ↦
      False.elim (hP.isPreordering.neg_one_notMem (hTP hneg1))⟩
  · have hT' : T.IsPreordering := IsPreordering.of_sumSq_le hT hneg1
    have hsum : .sumSq R ≤ hT'.adjoin (-f) := hT.trans (hT'.le_adjoin (-f))
    have hequiv : (∀ P : Subsemiring R, P.IsOrdering → T ≤ P → f ∈ P) ↔
        ∀ (P : Subsemiring R) (hP : P.IsOrdering),
          hT'.adjoin (-f) ≤ P → f ∈ P.supportIdeal hP.isSpanning := by
      refine ⟨fun h P hP hle ↦ ?_, fun h P hP hTP ↦ ?_⟩
      · obtain ⟨hTP, hnf⟩ := (hT'.adjoin_le_iff (-f)).mp hle
        exact (mem_supportIdeal hP.isSpanning).mpr (mem_support.mpr ⟨h P hP hTP, hnf⟩)
      · rcases isSpanning_def.mp hP.isSpanning f with hf | hnf
        · exact hf
        · exact (mem_support.mp ((mem_supportIdeal hP.isSpanning).mp
            (h P hP ((hT'.adjoin_le_iff (-f)).mpr ⟨hTP, hnf⟩)))).1
    rw [hequiv, forall_mem_supportIdeal_iff_exists_neg_even_pow_mem hsum f]
    refine exists_congr fun k ↦ ?_
    rw [hT'.mem_adjoin]
    exact ⟨fun ⟨t₁, ht₁, t₂, ht₂, heq⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, by linear_combination heq⟩,
      fun ⟨t₁, ht₁, t₂, ht₂, heq⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, by linear_combination heq⟩⟩

/-- Every ring ordering `P` on `R` induces a compatible strict linear order on the residue fraction
field `FractionRing (R ⧸ P.supportIdeal hP.isSpanning)` pulling back to `P`. -/
theorem IsOrdering.exists_ordered_fractionRing {P : Subsemiring R} (hP : P.IsOrdering) :
    let I := P.supportIdeal hP.isSpanning
    have _ : I.IsPrime := hP.isPrime_supportIdeal
    ∃ o : LinearOrder (FractionRing (R ⧸ I)),
      let _ := o
      IsStrictOrderedRing (FractionRing (R ⧸ I)) ∧
        ∀ x : R, x ∈ P ↔ 0 ≤ I.quotientToFractionRing x := by
  classical
  let I := P.supportIdeal hP.isSpanning
  have _ : I.IsPrime := hP.isPrime_supportIdeal
  let Q := localizedCone P hP.isPreordering.sumSq_le I
  have hQ_pre : Q.IsPreordering :=
    { mem_of_isSquare := mem_localizedCone_of_isSquare hP.isPreordering.sumSq_le I
      neg_one_notMem := by
        rintro ⟨s, hsI, p, hp, heq⟩
        have hker : s ^ 2 + p ∈ I := by
          rw [← Ideal.ker_quotientToFractionRing I, RingHom.mem_ker, map_add, map_pow]
          linear_combination -heq
        have hns2 : -(s ^ 2) ∈ P := by
          have hneg : -(s ^ 2 + p) ∈ P :=
            (mem_support.mp ((mem_supportIdeal hP.isSpanning).mp hker)).2
          simpa using P.add_mem hneg hp
        have hs2I : s ^ 2 ∈ I := (mem_supportIdeal hP.isSpanning).mpr
          (mem_support.mpr ⟨hP.isPreordering.pow_two_mem s, hns2⟩)
        exact hsI (‹I.IsPrime›.mem_of_pow_mem 2 hs2I) }
  have hQ_span : Q.IsSpanning := isSpanning_def.mpr fun z ↦ by
    obtain ⟨r, s, hsI, hz_eq⟩ := exists_quotientToFractionRing_mul_eq I z
    have hmul : I.quotientToFractionRing s ^ 2 * z = I.quotientToFractionRing (s * r) := by
      rw [map_mul]; linear_combination I.quotientToFractionRing s * hz_eq
    rcases isSpanning_def.mp hP.isSpanning (s * r) with hsr | hnsr
    · exact Or.inl ⟨s, hsI, s * r, hsr, hmul⟩
    · exact Or.inr ⟨s, hsI, -(s * r), hnsr, by rw [map_neg, mul_neg, hmul]⟩
  have hQ : Q.IsOrdering := hQ_pre.isOrdering_of_isSpanning hQ_span
  have hcomap : ∀ x : R, x ∈ P ↔ I.quotientToFractionRing x ∈ Q := fun x ↦ by
    refine ⟨fun hx ↦ le_comap_localizedCone hP.isPreordering.sumSq_le I hx, ?_⟩
    rintro ⟨s, hsI, p, hp, heq⟩
    have hker : s ^ 2 * x - p ∈ I := by
      rw [← Ideal.ker_quotientToFractionRing I, RingHom.mem_ker, map_sub, map_mul, map_pow]
      linear_combination heq
    have hs2x : s ^ 2 * x ∈ P := by
      have h1 : s ^ 2 * x - p ∈ P := (mem_support.mp ((mem_supportIdeal hP.isSpanning).mp hker)).1
      simpa using P.add_mem h1 hp
    by_contra hxP
    have hnx : -x ∈ P := (isSpanning_def.mp hP.isSpanning x).resolve_left hxP
    have hns2x : -(s ^ 2 * x) ∈ P := by
      simpa [mul_neg] using P.mul_mem (hP.isPreordering.pow_two_mem s) hnx
    have hmemI : s ^ 2 * x ∈ I :=
      (mem_supportIdeal hP.isSpanning).mpr (mem_support.mpr ⟨hs2x, hns2x⟩)
    rcases ‹I.IsPrime›.mem_or_mem hmemI with hs2I | hxI
    · exact hsI (‹I.IsPrime›.mem_of_pow_mem 2 hs2I)
    · exact hxP ((mem_support.mp ((mem_supportIdeal hP.isSpanning).mp hxI)).1)
  let o := LinearOrder.ofAddSubmonoid hQ.isPreordering.isPointed hQ.isSpanning
  let _ := o
  have _ : IsOrderedRing (FractionRing (R ⧸ I)) :=
    IsOrderedRing.ofSubsemiring hQ.isPreordering.isPointed
  refine ⟨o, inferInstance, fun x ↦ ?_⟩
  rw [hcomap x]
  change I.quotientToFractionRing x ∈ Q ↔ I.quotientToFractionRing x - 0 ∈ Q
  rw [sub_zero]

/-- **Real-Closed Residue Representation**: every ring ordering `P` on `R` is induced by a ring
homomorphism `φ : R →+* F` into a real closed field `F` in the same universe with kernel
`P.supportIdeal hP.isSpanning` and `x ∈ P ↔ 0 ≤ φ x`. -/
theorem IsOrdering.exists_realClosed_ringHom {P : Subsemiring R} (hP : P.IsOrdering) :
    ∃ (F : Type u) (field : Field F) (order : LinearOrder F),
      let _ : Field F := field
      let _ : LinearOrder F := order
      IsStrictOrderedRing F ∧ IsRealClosed F ∧
        ∃ φ : R →+* F, RingHom.ker φ = P.supportIdeal hP.isSpanning ∧
          ∀ x : R, x ∈ P ↔ 0 ≤ φ x := by
  let I := P.supportIdeal hP.isSpanning
  have _ : I.IsPrime := hP.isPrime_supportIdeal
  obtain ⟨oK, hoK, hmem⟩ := hP.exists_ordered_fractionRing
  let _ := oK
  have _ := hoK
  obtain ⟨F, field, order, hoF, hrF, ι, hmono, -⟩ :=
    TauCeti.RealClosure.exists_realClosure (FractionRing (R ⧸ I))
  let _ : Field F := field
  let _ : LinearOrder F := order
  refine ⟨F, field, order, hoF, hrF, ι.comp I.quotientToFractionRing, ?_, fun x ↦ ?_⟩
  · ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, (ι.injective.eq_iff' (map_zero ι)),
      ← RingHom.mem_ker, Ideal.ker_quotientToFractionRing]
  · rw [hmem x, RingHom.comp_apply, ← map_zero ι, hmono.le_iff_le]

/-- **Real-Closed Separation Theorem**: if `T : Subsemiring R` contains all sums of squares and
`-(f ^ (2 * k)) ∉ T` for every `k : ℕ`, there exist a real closed field `F` and `φ : R →+* F`
mapping `T` to nonnegative elements with `φ f ≠ 0`. -/
theorem exists_realClosed_ringHom_of_forall_neg_even_pow_notMem {T : Subsemiring R}
    (hT : .sumSq R ≤ T) {f : R} (hf : ∀ k : ℕ, -(f ^ (2 * k)) ∉ T) :
    ∃ (F : Type u) (field : Field F) (order : LinearOrder F),
      let _ : Field F := field
      let _ : LinearOrder F := order
      IsStrictOrderedRing F ∧ IsRealClosed F ∧
        ∃ φ : R →+* F, (∀ t ∈ T, 0 ≤ φ t) ∧ φ f ≠ 0 := by
  have hnot : ¬ ∀ (P : Subsemiring R) (hP : P.IsOrdering),
      T ≤ P → f ∈ P.supportIdeal hP.isSpanning := by
    rw [forall_mem_supportIdeal_iff_exists_neg_even_pow_mem hT f]
    push Not; exact hf
  push Not at hnot
  obtain ⟨P, hP, hTP, hfP⟩ := hnot
  obtain ⟨F, field, order, hoF, hrF, φ, hker, hiff⟩ := hP.exists_realClosed_ringHom
  let _ : Field F := field
  let _ : LinearOrder F := order
  exact ⟨F, field, order, hoF, hrF, φ, fun t ht ↦ (hiff t).mp (hTP ht),
    fun h0 ↦ hfP (hker ▸ RingHom.mem_ker.mpr h0)⟩

end LocalizedCone

end Subsemiring

/-! ### Quadratic modules, generated closures, and preordering product bridge -/

namespace AddSubmonoid

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- An additive submonoid `M` of a commutative semiring `R` is a *quadratic module* if `1 ∈ M` and
`a ^ 2 * x ∈ M` for all `a : R` and `x ∈ M`. -/
def IsQuadraticModule (M : AddSubmonoid R) : Prop :=
  (1 : R) ∈ M ∧ ∀ (a : R) ⦃x : R⦄, x ∈ M → a ^ 2 * x ∈ M

/-- Explicit definitional formula for `AddSubmonoid.IsQuadraticModule`. -/
theorem isQuadraticModule_def (M : AddSubmonoid R) :
    M.IsQuadraticModule = ((1 : R) ∈ M ∧ ∀ (a : R) ⦃x : R⦄, x ∈ M → a ^ 2 * x ∈ M) := rfl

/-- Unfolding characterization of `AddSubmonoid.IsQuadraticModule`. -/
@[simp, grind =] theorem isQuadraticModule_iff {M : AddSubmonoid R} :
    M.IsQuadraticModule ↔ (1 : R) ∈ M ∧ ∀ (a : R) ⦃x : R⦄, x ∈ M → a ^ 2 * x ∈ M := Iff.rfl

namespace IsQuadraticModule

/-- Every quadratic module contains `1`. -/
theorem one_mem {M : AddSubmonoid R} (hM : M.IsQuadraticModule) : (1 : R) ∈ M := hM.1

/-- Closure of a quadratic module under multiplication on the left by squares. -/
theorem sq_mul_mem {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (a : R) {x : R} (hx : x ∈ M) :
    a ^ 2 * x ∈ M := hM.2 a hx

/-- Every quadratic module contains all squares `a ^ 2`. -/
theorem sq_mem {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (a : R) : a ^ 2 ∈ M := by
  simpa using hM.sq_mul_mem a hM.one_mem

/-- Every quadratic module contains `AddSubmonoid.sumSq R`. -/
theorem sumSq_le {M : AddSubmonoid R} (hM : M.IsQuadraticModule) : AddSubmonoid.sumSq R ≤ M := by
  rw [← AddSubmonoid.closure_isSquare, AddSubmonoid.closure_le]
  rintro _ ⟨a, rfl⟩; simpa [sq] using hM.sq_mem a

/-- Every quadratic module contains all sums of squares. -/
theorem mem_of_isSumSq {M : AddSubmonoid R} (hM : M.IsQuadraticModule) {s : R} (hs : IsSumSq s) :
    s ∈ M := hM.sumSq_le (mem_sumSq.mpr hs)

/-- Closure of a quadratic module under multiplication by sums of squares. -/
theorem isSumSq_mul_mem {M : AddSubmonoid R} (hM : M.IsQuadraticModule) {s : R} (hs : IsSumSq s)
    {x : R} (hx : x ∈ M) : s * x ∈ M := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => rw [add_mul, ← sq]; exact M.add_mem (hM.sq_mul_mem a hx) ih

/-- Every quadratic module contains all natural number casts `(n : R)`. -/
theorem natCast_mem {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (n : ℕ) : (n : R) ∈ M :=
  hM.mem_of_isSumSq (IsSumSq.natCast n)

end IsQuadraticModule

/-- `AddSubmonoid.sumSq R` is the smallest quadratic module of `R`. -/
theorem isQuadraticModule_sumSq : (AddSubmonoid.sumSq R).IsQuadraticModule :=
  ⟨mem_sumSq.mpr IsSumSq.one, fun a _ hx ↦
    mem_sumSq.mpr ((IsSquare.sq a).isSumSq.mul (mem_sumSq.mp hx))⟩

/-- The full additive submonoid `⊤` is a quadratic module. -/
theorem isQuadraticModule_top : (⊤ : AddSubmonoid R).IsQuadraticModule :=
  ⟨trivial, fun _ _ _ ↦ trivial⟩

/-- On a nontrivial commutative semiring, `⊥` is not a quadratic module. -/
theorem not_isQuadraticModule_bot [Nontrivial R] : ¬ (⊥ : AddSubmonoid R).IsQuadraticModule :=
  fun h ↦ one_ne_zero (AddSubmonoid.mem_bot.mp h.1)

/-- The *quadratic module generated by* `G ⊆ R`, defined as the additive submonoid generated by all
squares `a ^ 2` and square-weighted generators `a ^ 2 * g` (`g ∈ G`). -/
def quadraticModuleClosure (G : Set R) : AddSubmonoid R :=
  AddSubmonoid.closure (Set.range (fun a : R ↦ a ^ 2) ∪ {y : R | ∃ a : R, ∃ g ∈ G, y = a ^ 2 * g})

/-- Explicit definitional formula for `AddSubmonoid.quadraticModuleClosure`. -/
theorem quadraticModuleClosure_def (G : Set R) :
    quadraticModuleClosure G = AddSubmonoid.closure
      (Set.range (fun a : R ↦ a ^ 2) ∪ {y : R | ∃ a : R, ∃ g ∈ G, y = a ^ 2 * g}) := rfl

/-- `AddSubmonoid.quadraticModuleClosure G` is a quadratic module. -/
theorem isQuadraticModule_quadraticModuleClosure (G : Set R) :
    (quadraticModuleClosure G).IsQuadraticModule := by
  refine ⟨subset_closure (Or.inl ⟨1, one_pow 2⟩), fun a x hx ↦ ?_⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨b, rfl⟩ | ⟨b, g, hg, rfl⟩
    · exact subset_closure (Or.inl ⟨a * b, by ring⟩)
    · exact subset_closure (Or.inr ⟨a * b, g, hg, by ring⟩)
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add]; exact (quadraticModuleClosure G).add_mem ihx ihy

/-- Every generator in `G` belongs to `AddSubmonoid.quadraticModuleClosure G`. -/
theorem subset_quadraticModuleClosure (G : Set R) : G ⊆ (quadraticModuleClosure G : Set R) :=
  fun g hg ↦ subset_closure (Or.inr ⟨1, g, hg, by simp⟩)

/-- Least-extension universal property of `AddSubmonoid.quadraticModuleClosure` among quadratic
modules. -/
theorem quadraticModuleClosure_le_iff {G : Set R} {M : AddSubmonoid R} (hM : M.IsQuadraticModule) :
    quadraticModuleClosure G ≤ M ↔ G ⊆ (M : Set R) := by
  refine ⟨fun h ↦ (subset_quadraticModuleClosure G).trans h, fun hG ↦ ?_⟩
  rw [quadraticModuleClosure_def, AddSubmonoid.closure_le]
  rintro y (⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩)
  · exact hM.sq_mem a
  · exact hM.sq_mul_mem a (hG hg)

end CommSemiring

section SupportIdeal

variable {R : Type*} [CommRing R]

namespace IsQuadraticModule

/-- When `2` is a unit in `R`, the support `M ∩ -M` of a quadratic module `M` is an ideal of `R`. -/
def supportIdeal {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (h2 : IsUnit (2 : R)) :
    Ideal R where
  __ := M.support
  smul_mem' r {x} hx := by
    obtain ⟨half, hhalf⟩ := h2.exists_right_inv
    change x ∈ M ∧ -x ∈ M at hx
    change r • x ∈ M ∧ -(r • x) ∈ M
    have hid : ∀ u : R, u * x = ((1 + u) * half) ^ 2 * x + ((1 - u) * half) ^ 2 * (-x) :=
      fun u ↦ by
        have h1 : u = ((1 + u) * half) ^ 2 - ((1 - u) * half) ^ 2 := by
          linear_combination (-u - u * half * 2) * hhalf
        conv_lhs => rw [h1]
        ring
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, hid r]
      exact M.add_mem (hM.sq_mul_mem _ hx.1) (hM.sq_mul_mem _ hx.2)
    · rw [smul_eq_mul, ← neg_mul, hid (-r)]
      exact M.add_mem (hM.sq_mul_mem _ hx.1) (hM.sq_mul_mem _ hx.2)

/-- Explicit carrier formula for `AddSubmonoid.IsQuadraticModule.supportIdeal`. -/
theorem supportIdeal_def {M : AddSubmonoid R} (hM : M.IsQuadraticModule) (h2 : IsUnit (2 : R)) :
    (hM.supportIdeal h2).toAddSubgroup = M.support := rfl

/-- Membership characterization of `AddSubmonoid.IsQuadraticModule.supportIdeal`. -/
@[simp, grind =] theorem mem_supportIdeal_iff {M : AddSubmonoid R} (hM : M.IsQuadraticModule)
    (h2 : IsUnit (2 : R)) {x : R} :
    x ∈ hM.supportIdeal h2 ↔ x ∈ M ∧ -x ∈ M := Iff.rfl

end IsQuadraticModule

end SupportIdeal

end AddSubmonoid

namespace Subsemiring

section PreorderingClosure

variable {R : Type*} [CommSemiring R]

/-- A subsemiring `S` is a quadratic module as an additive submonoid if and only if `.sumSq R ≤ S`.
-/
theorem isQuadraticModule_toAddSubmonoid_iff {S : Subsemiring R} :
    S.toAddSubmonoid.IsQuadraticModule ↔ .sumSq R ≤ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨S.one_mem, fun a _ hx ↦
    S.mul_mem (h (mem_sumSq.mpr (IsSquare.sq a).isSumSq)) hx⟩⟩
  rw [← closure_isSquare, closure_le]
  rintro _ ⟨a, rfl⟩; simpa [sq] using h.sq_mem a

/-- Every ring preordering is a quadratic module as an additive submonoid. -/
theorem IsPreordering.isQuadraticModule {A : Type*} [CommRing A] {P : Subsemiring A}
    (hP : P.IsPreordering) : P.toAddSubmonoid.IsQuadraticModule :=
  isQuadraticModule_toAddSubmonoid_iff.mpr hP.sumSq_le

/-- The *preordering closure* of `G ⊆ R` as a subsemiring, generated by all squares and `G`. -/
def preorderingClosure (G : Set R) : Subsemiring R :=
  Subsemiring.closure (Set.range (fun a : R ↦ a ^ 2) ∪ G)

/-- Explicit definitional formula for `Subsemiring.preorderingClosure`. -/
theorem preorderingClosure_def (G : Set R) :
    preorderingClosure G = Subsemiring.closure (Set.range (fun a : R ↦ a ^ 2) ∪ G) := rfl

/-- `Subsemiring.preorderingClosure G` contains `Subsemiring.sumSq R`. -/
theorem sumSq_le_preorderingClosure (G : Set R) : .sumSq R ≤ preorderingClosure G := by
  rw [← closure_isSquare, closure_le]
  rintro _ ⟨a, rfl⟩; exact subset_closure (Or.inl ⟨a, sq a⟩)

/-- `Subsemiring.preorderingClosure G` contains the generating set `G`. -/
theorem subset_preorderingClosure (G : Set R) : G ⊆ (preorderingClosure G : Set R) :=
  fun _ hg ↦ subset_closure (Or.inr hg)

/-- Universal property of `Subsemiring.preorderingClosure G`. -/
@[simp] theorem preorderingClosure_le_iff {G : Set R} {S : Subsemiring R} :
    preorderingClosure G ≤ S ↔ .sumSq R ≤ S ∧ G ⊆ (S : Set R) := by
  rw [preorderingClosure_def, closure_le, Set.union_subset_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← closure_isSquare, closure_le]
    rintro _ ⟨a, rfl⟩; exact h ⟨a, sq a⟩
  · rintro _ ⟨a, rfl⟩; exact h (mem_sumSq.mpr (IsSquare.sq a).isSumSq)

/-- The preordering generated by `G` coincides with the quadratic module generated by the
multiplicative submonoid `Submonoid.closure G` of finite products of elements of `G`. -/
theorem preorderingClosure_toAddSubmonoid_eq_quadraticModuleClosure (G : Set R) :
    (preorderingClosure G).toAddSubmonoid =
      AddSubmonoid.quadraticModuleClosure (Submonoid.closure G : Set R) := by
  refine le_antisymm ?_ ?_
  · let M : Submonoid R :=
      { carrier := {y : R | ∃ a : R, ∃ m ∈ Submonoid.closure G, y = a ^ 2 * m}
        one_mem' := ⟨1, 1, Submonoid.one_mem _, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a, m₁, hm₁, rfl⟩ ⟨b, m₂, hm₂, rfl⟩
          exact ⟨a * b, m₁ * m₂, Submonoid.mul_mem _ hm₁ hm₂, by ring⟩ }
    have hM_le : M.subsemiringClosure.toAddSubmonoid ≤
        AddSubmonoid.quadraticModuleClosure (Submonoid.closure G : Set R) := by
      rw [Submonoid.subsemiringClosure_toAddSubmonoid, AddSubmonoid.closure_le]
      rintro y ⟨a, m, hm, rfl⟩
      exact AddSubmonoid.subset_closure (Or.inr ⟨a, m, hm, rfl⟩)
    have hpre_le : preorderingClosure G ≤ M.subsemiringClosure := by
      rw [preorderingClosure_def, Submonoid.subsemiringClosure_eq_closure, closure_le]
      rintro y (⟨a, rfl⟩ | hg)
      · exact subset_closure ⟨a, 1, Submonoid.one_mem _, by simp⟩
      · exact subset_closure ⟨1, y, Submonoid.subset_closure hg, by simp⟩
    exact (show (preorderingClosure G).toAddSubmonoid ≤ M.subsemiringClosure.toAddSubmonoid from
      hpre_le).trans hM_le
  · rw [AddSubmonoid.quadraticModuleClosure_le_iff
      (isQuadraticModule_toAddSubmonoid_iff.mpr (sumSq_le_preorderingClosure G))]
    exact Submonoid.closure_le.mpr (subset_preorderingClosure G)

end PreorderingClosure

end Subsemiring
