module

public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Finsupp.Encodable

/-!
# Beurling Prime and Integer Systems and Diophantine Approximation

This module develops Beurling generalized prime sets and sequences, generated Beurling integer
submonoids, unique prime factorization, canonical strictly increasing enumerations, counting
functions, the classical ordinary-prime realization, sub-semigroup polynomial gap inheritance, and
the Beurling irrationality measure.

## Main declarations

- `PaperLib.Beurling.IsPrimeSet`, `PaperLib.Beurling.isPrimeSet_iff`,
  `PaperLib.Beurling.IsPrimeSeq`,
  `PaperLib.Beurling.isPrimeSeq_iff`: Beurling prime sets $P \subseteq \mathbb{R}$ and strictly
  increasing
  Beurling prime sequences $q : \mathbb{N} \to \mathbb{R}$.
- `PaperLib.Beurling.integers`, `PaperLib.Beurling.integers_def`, `PaperLib.Beurling.primeCounting`,
  `PaperLib.Beurling.integerCounting`: the generated multiplicative submonoid $\mathbb{N}_P =
  \langle P
  \rangle \subseteq \mathbb{R}$ and the counting functions $\pi_P(x)$ and $N_P(x)$.
- `PaperLib.Beurling.factorizationMulEquiv`, `PaperLib.Beurling.integerSeq`,
  `PaperLib.Beurling.integerSeq_strictMono`,
  `PaperLib.Beurling.range_integerSeq`, `PaperLib.Beurling.tendsto_integerSeq_atTop`,
  `PaperLib.Beurling.eq_integerSeq`:
  unique prime factorization $(P \to_0 \mathbb{N}) \simeq^* \mathbb{N}_P$ and canonical strictly
  increasing enumeration $(\nu_n)_{n \in \mathbb{N}}$ of $\mathbb{N}_P$ for nonempty $P$.
- `PaperLib.Beurling.ordinaryPrimeSet`, `PaperLib.Beurling.isPrimeSet_ordinaryPrimeSet`,
  `PaperLib.Beurling.integers_ordinaryPrimeSet_coe`,
  `PaperLib.Beurling.integerSeq_ordinaryPrimeSet`,
  `PaperLib.Beurling.primeCounting_ordinaryPrimeSet`,
  `PaperLib.Beurling.integerCounting_ordinaryPrimeSet`:
  realization of the classical rational primes inside `PaperLib.Beurling.IsPrimeSet`.
- `PaperLib.Beurling.HasPolyGap`, `PaperLib.Beurling.hasPolyGap_iff`,
  `PaperLib.Beurling.HasPolyGap.of_subset`:
  polynomial consecutive-gap condition $\nu_{n+1} - \nu_n \ge c \nu_{n+1}^{-C}$ and inheritance by
  sub-semigroups $P_1 \subseteq P_2$.
- `PaperLib.Beurling.approxExponentSet`, `PaperLib.Beurling.irrationalityMeasure`,
  `PaperLib.Beurling.irrationalityMeasure_eq_sSup`, `PaperLib.Beurling.irrationalityMeasure_mono`,
  `PaperLib.Beurling.irrationalityMeasure_empty`, `PaperLib.Beurling.irrationalityMeasure_of_neg`,
  `PaperLib.Beurling.irrationalityMeasure_div_eq_top`: Beurling irrationality measure $\mu_P(x) \in
  [0, \infty]$ and its order, monotonicity, and Beurling-rational pole properties.

## References

* Frederik Broucke, Athanasios Kouroupis, Karl-Mikael Perfekt, *A note on Bohr's theorem for
  Beurling integer systems*, arXiv:2301.11782 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Beurling

open Filter Set
open scoped ENNReal NNReal

/-! ### Beurling prime sets, prime sequences, and generated integers -/

/-- A subset $P \subseteq \mathbb{R}$ is a Beurling prime set if every $p \in P$ satisfies
$1 < p$, every bounded interval $(1, x]$ meets $P$ in a finite set, and the family
$\{\log p : p \in P\}$ is linearly independent over $\mathbb{Q}$. -/
structure IsPrimeSet (P : Set ℝ) : Prop where
  /-- Every Beurling prime exceeds $1$. -/
  one_lt : ∀ ⦃p : ℝ⦄, p ∈ P → 1 < p
  /-- Every bounded interval $(1, x]$ contains only finitely many elements of $P$. -/
  finite_inter_Ioc : ∀ x : ℝ, (P ∩ Set.Ioc 1 x).Finite
  /-- The logarithms of elements of $P$ are linearly independent over $\mathbb{Q}$. -/
  linearIndependent_log : LinearIndependent ℚ (fun p : P ↦ Real.log p.val)

/-- Characterization of `PaperLib.Beurling.IsPrimeSet` by its three defining axioms. -/
@[grind =]
theorem isPrimeSet_iff {P : Set ℝ} :
    IsPrimeSet P ↔
      (∀ ⦃p : ℝ⦄, p ∈ P → 1 < p) ∧
      (∀ x : ℝ, (P ∩ Set.Ioc 1 x).Finite) ∧
      LinearIndependent ℚ (fun p : P ↦ Real.log p.val) :=
  ⟨fun h ↦ ⟨h.one_lt, h.finite_inter_Ioc, h.linearIndependent_log⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A sequence $q : \mathbb{N} \to \mathbb{R}$ is a Beurling prime sequence if it is strictly
increasing, satisfies $1 < q_0$, diverges to $+\infty$, and has $\mathbb{Q}$-linearly independent
logarithms $\{\log(q_n) : n \in \mathbb{N}\}$. -/
structure IsPrimeSeq (q : ℕ → ℝ) : Prop where
  /-- The sequence $q$ is strictly increasing. -/
  strictMono : StrictMono q
  /-- The initial prime satisfies $1 < q_0$. -/
  one_lt_zero : 1 < q 0
  /-- The sequence $q_n$ diverges to $+\infty$. -/
  tendsto_atTop : Tendsto q atTop atTop
  /-- The logarithms $\log(q_n)$ are linearly independent over $\mathbb{Q}$. -/
  linearIndependent_log : LinearIndependent ℚ (fun n : ℕ ↦ Real.log (q n))

/-- Characterization of `PaperLib.Beurling.IsPrimeSeq` by its four defining properties. -/
@[grind =]
theorem isPrimeSeq_iff {q : ℕ → ℝ} :
    IsPrimeSeq q ↔
      StrictMono q ∧ 1 < q 0 ∧ Tendsto q atTop atTop ∧
      LinearIndependent ℚ (fun n : ℕ ↦ Real.log (q n)) :=
  ⟨fun h ↦ ⟨h.strictMono, h.one_lt_zero, h.tendsto_atTop, h.linearIndependent_log⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The empty subset $\emptyset \subseteq \mathbb{R}$ is a Beurling prime set. -/
theorem isPrimeSet_empty : IsPrimeSet (∅ : Set ℝ) :=
  ⟨fun _ h ↦ h.elim, fun _ ↦ by simp, linearIndependent_empty_type⟩

/-- Subsets of Beurling prime sets are Beurling prime sets. -/
theorem IsPrimeSet.mono {P₁ P₂ : Set ℝ} (h₂ : IsPrimeSet P₂) (hsub : P₁ ⊆ P₂) :
    IsPrimeSet P₁ := by
  refine ⟨fun p hp ↦ h₂.one_lt (hsub hp), fun x ↦ ?_, ?_⟩
  · exact (h₂.finite_inter_Ioc x).subset (Set.inter_subset_inter_left _ hsub)
  · exact h₂.linearIndependent_log.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- For any Beurling prime set $P$ and $x \in \mathbb{R}$, $P \cap (-\infty, x]$ equals
$P \cap (1, x]$ and is therefore finite. -/
theorem IsPrimeSet.inter_Iic_eq_inter_Ioc {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    P ∩ Set.Iic x = P ∩ Set.Ioc 1 x := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
  exact ⟨fun ⟨hp, hpx⟩ ↦ ⟨hp, hP.one_lt hp, hpx⟩, fun ⟨hp, _, hpx⟩ ↦ ⟨hp, hpx⟩⟩

/-- Every bounded interval $(-\infty, x]$ meets a Beurling prime set $P$ in a finite set. -/
theorem IsPrimeSet.finite_inter_Iic {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    (P ∩ Set.Iic x).Finite := by
  rw [hP.inter_Iic_eq_inter_Ioc]
  exact hP.finite_inter_Ioc x

/-- Every Beurling prime set is countable. -/
theorem IsPrimeSet.countable {P : Set ℝ} (hP : IsPrimeSet P) : P.Countable := by
  have hcov : P = ⋃ n : ℕ, P ∩ Set.Iic (n : ℝ) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    obtain ⟨n, hn⟩ := exists_nat_ge p
    exact ⟨n, hp, hn⟩
  rw [hcov]
  exact Set.countable_iUnion fun n ↦ (hP.finite_inter_Iic (n : ℝ)).countable

/-- Every term of a Beurling prime sequence strictly exceeds $1$. -/
theorem IsPrimeSeq.one_lt {q : ℕ → ℝ} (hq : IsPrimeSeq q) (n : ℕ) : 1 < q n :=
  hq.one_lt_zero.trans_le (hq.strictMono.monotone (Nat.zero_le n))

/-- Every term of a Beurling prime sequence is strictly positive. -/
theorem IsPrimeSeq.pos {q : ℕ → ℝ} (hq : IsPrimeSeq q) (n : ℕ) : 0 < q n :=
  zero_lt_one.trans (hq.one_lt n)

/-- The range of a Beurling prime sequence is an infinite Beurling prime set. -/
theorem IsPrimeSeq.isPrimeSet_range {q : ℕ → ℝ} (hq : IsPrimeSeq q) :
    IsPrimeSet (Set.range q) := by
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hq.one_lt n
  · obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hq.tendsto_atTop (x + 1)).exists_forall_of_atTop
    refine ((Finset.range N).image q).finite_toSet.subset ?_
    rintro _ ⟨⟨n, rfl⟩, _, hqx⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨n, ?_, rfl⟩
    by_contra! hle
    linarith [hN n hle]
  · let e : ℕ ≃ Set.range q := Equiv.ofInjective q hq.strictMono.injective
    have hcomp : (fun p : Set.range q ↦ Real.log p.val) ∘ e = fun n : ℕ ↦ Real.log (q n) := by
      ext n; rfl
    exact (linearIndependent_equiv e).mp (hcomp ▸ hq.linearIndependent_log)

/-- The range of a Beurling prime sequence is infinite. -/
theorem IsPrimeSeq.infinite_range {q : ℕ → ℝ} (hq : IsPrimeSeq q) :
    (Set.range q).Infinite :=
  Set.infinite_range_of_injective hq.strictMono.injective

/-- Order isomorphism `ℕ ≃o S` enumerating any infinite subset $S \subseteq \mathbb{R}$ that meets
every interval $(-\infty, x]$ in a finite set. -/
noncomputable def orderIsoNatOfLocallyFinite {S : Set ℝ}
    (hfin : ∀ x : ℝ, (S ∩ Set.Iic x).Finite) (hinf : S.Infinite) : ℕ ≃o S := by
  classical
  have hwf : WellFoundedLT S := by
    refine RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f ↦ ?_⟩
    have hf_anti : StrictAnti (fun n : ℕ ↦ (f n).val) := fun m n hmn ↦
      (RelEmbedding.map_rel_iff f).mpr hmn
    have hmem : ∀ n : ℕ, (f n).val ∈ S ∩ Set.Iic (f 0).val := fun n ↦
      ⟨(f n).property, hf_anti.antitone (Nat.zero_le n)⟩
    exact (hfin (f 0).val).not_infinite
      ((Set.infinite_range_of_injective hf_anti.injective).mono (Set.range_subset_iff.mpr hmem))
  have : WellFoundedLT S := hwf
  have : Infinite S := hinf.to_subtype
  have hsucc : ∀ a : S, ∃ b : S, a < b := fun a ↦ by
    by_contra! hmax
    exact hinf ((hfin a.val).subset fun x hx ↦ ⟨hx, hmax ⟨x, hx⟩⟩)
  have hmin_ex : ∃ a : S, ∀ b : S, a ≤ b := by
    obtain ⟨a, _, ha⟩ := hwf.has_min Set.univ Set.univ_nonempty
    exact ⟨a, fun b ↦ not_lt.mp (ha b trivial)⟩
  let s₀ : S := Classical.choose hmin_ex
  have hs₀_min : ∀ b : S, s₀ ≤ b := Classical.choose_spec hmin_ex
  let next : S → S := fun a ↦ Classical.choose (hwf.has_min {b : S | a < b} (hsucc a))
  have hnext : ∀ a : S, a < next a ∧ ∀ b : S, a < b → ¬ b < next a :=
    fun a ↦ Classical.choose_spec (hwf.has_min {b : S | a < b} (hsucc a))
  let seq : ℕ → S := Nat.rec s₀ (fun _ a ↦ next a)
  have hstrict : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ (hnext (seq n)).1
  have hsurj : Function.Surjective seq := by
    intro x
    by_contra hx
    obtain ⟨y, hy_mem, _⟩ := hwf.has_min {z : S | z ∉ Set.range seq} ⟨x, hx⟩
    by_cases hy0 : y = s₀
    · exact hy_mem ⟨0, hy0.symm⟩
    · have hlt0 : s₀ < y := lt_of_le_of_ne (hs₀_min y) (Ne.symm hy0)
      have hfin_below : {n : ℕ | seq n < y}.Finite :=
        ((hfin y.val).preimage (Subtype.val_injective.comp hstrict.injective).injOn).subset
          fun n hn ↦ ⟨(seq n).property, le_of_lt hn⟩
      have hne_below : {n : ℕ | seq n < y}.Nonempty := ⟨0, hlt0⟩
      let m := hfin_below.toFinset.max' (hfin_below.toFinset_nonempty.mpr hne_below)
      have hm_lt : seq m < y := hfin_below.mem_toFinset.mp
        (Finset.max'_mem _ (hfin_below.toFinset_nonempty.mpr hne_below))
      have hm1_nlt : ¬ seq (m + 1) < y := fun hlt1 ↦
        Nat.not_succ_le_self m (Finset.le_max' _ (m + 1) (hfin_below.mem_toFinset.mpr hlt1))
      have hy_eq : y = seq (m + 1) :=
        le_antisymm (le_of_not_gt hm1_nlt) (not_lt.mp ((hnext (seq m)).2 y hm_lt))
      exact hy_mem ⟨m + 1, hy_eq.symm⟩
  exact StrictMono.orderIsoOfSurjective seq hstrict hsurj

/-- The canonical enumeration `orderIsoNatOfLocallyFinite` of a locally finite infinite subset of
$\mathbb{R}$ diverges to $+\infty$. -/
theorem tendsto_coe_orderIsoNatOfLocallyFinite {S : Set ℝ}
    (hfin : ∀ x : ℝ, (S ∩ Set.Iic x).Finite) (hinf : S.Infinite) :
    Tendsto (fun n ↦ (orderIsoNatOfLocallyFinite hfin hinf n : ℝ)) atTop atTop := by
  let e := orderIsoNatOfLocallyFinite hfin hinf
  have hstrict : StrictMono (fun n ↦ (e n : ℝ)) := fun _ _ hmn ↦ e.strictMono hmn
  rw [tendsto_atTop_atTop]
  intro b
  have hfb : {n : ℕ | (e n : ℝ) ≤ b}.Finite :=
    ((hfin b).preimage hstrict.injective.injOn).subset fun n hn ↦ ⟨(e n).property, hn⟩
  classical
  refine ⟨hfb.toFinset.sup id + 1, fun n hn ↦ ?_⟩
  by_contra! hle
  have hsup : n ≤ hfb.toFinset.sup id := Finset.le_sup (f := id) (hfb.mem_toFinset.mpr hle.le)
  omega

/-- An infinite Beurling prime set is uniquely enumerated by a Beurling prime sequence. -/
theorem IsPrimeSet.exists_unique_isPrimeSeq {P : Set ℝ} (hP : IsPrimeSet P) (hinf : P.Infinite) :
    ∃! q : ℕ → ℝ, IsPrimeSeq q ∧ Set.range q = P := by
  let e := orderIsoNatOfLocallyFinite hP.finite_inter_Iic hinf
  let q : ℕ → ℝ := fun n ↦ (e n).val
  have hq_strict : StrictMono q := fun _ _ hmn ↦ e.strictMono hmn
  have hq_range : Set.range q = P := by
    ext x
    simp only [Set.mem_range, q]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).property,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have hq_seq : IsPrimeSeq q :=
    ⟨hq_strict, hP.one_lt (e 0).property,
     tendsto_coe_orderIsoNatOfLocallyFinite hP.finite_inter_Iic hinf,
     hP.linearIndependent_log.comp e e.injective⟩
  refine ⟨q, ⟨hq_seq, hq_range⟩, fun q' ⟨hq'_seq, hq'_range⟩ ↦ ?_⟩
  exact hq'_seq.strictMono.eq_of_range_eq hq_strict (hq'_range.trans hq_range.symm)

/-- The multiplicative submonoid $\mathbb{N}_P = \langle P \rangle \subseteq \mathbb{R}$ of
Beurling integers generated by $P \subseteq \mathbb{R}$. -/
def integers (P : Set ℝ) : Submonoid ℝ :=
  Submonoid.closure P

/-- Definitional unfolding of `PaperLib.Beurling.integers`. -/
theorem integers_def (P : Set ℝ) : integers P = Submonoid.closure P := by rfl

@[simp, grind =]
theorem mem_integers_iff {P : Set ℝ} {x : ℝ} :
    x ∈ integers P ↔ x ∈ Submonoid.closure P := by rfl

@[simp]
theorem integers_empty : integers (∅ : Set ℝ) = ⊥ :=
  Submonoid.closure_empty

/-- The unit $1$ belongs to `PaperLib.Beurling.integers P` for every subset $P \subseteq
\mathbb{R}$. -/
theorem one_mem_integers (P : Set ℝ) : (1 : ℝ) ∈ integers P :=
  (integers P).one_mem

/-- Every generator $p \in P$ belongs to `PaperLib.Beurling.integers P`. -/
theorem subset_integers (P : Set ℝ) : P ⊆ (integers P : Set ℝ) :=
  Submonoid.subset_closure

/-- Monotonicity of `PaperLib.Beurling.integers` under inclusion of generator sets. -/
theorem integers_mono {P₁ P₂ : Set ℝ} (h : P₁ ⊆ P₂) : integers P₁ ≤ integers P₂ :=
  Submonoid.closure_mono h

/-- Every Beurling integer generated by a subset of $(1, \infty)$ is $\ge 1$. -/
theorem one_le_of_mem_integers {P : Set ℝ} (hP : ∀ ⦃p : ℝ⦄, p ∈ P → 1 < p)
    {x : ℝ} (hx : x ∈ integers P) : 1 ≤ x := by
  induction hx using Submonoid.closure_induction with
  | mem p hp => exact (hP hp).le
  | one => exact le_rfl
  | mul a b _ _ ha hb => exact one_le_mul_of_one_le_of_one_le ha hb

/-- Every Beurling integer of a Beurling prime set is $\ge 1$. -/
theorem IsPrimeSet.one_le_of_mem_integers {P : Set ℝ} (hP : IsPrimeSet P)
    {x : ℝ} (hx : x ∈ integers P) : 1 ≤ x :=
  PaperLib.Beurling.one_le_of_mem_integers hP.one_lt hx

/-- Every Beurling integer of a Beurling prime set is strictly positive. -/
theorem IsPrimeSet.pos_of_mem_integers {P : Set ℝ} (hP : IsPrimeSet P)
    {x : ℝ} (hx : x ∈ integers P) : 0 < x :=
  zero_lt_one.trans_le (hP.one_le_of_mem_integers hx)

/-- The Beurling prime counting function $\pi_P(x) = \#\{p \in P : p \le x\}$. -/
noncomputable def primeCounting (P : Set ℝ) (x : ℝ) : ℕ :=
  (P ∩ Set.Iic x).ncard

/-- Definitional unfolding of `PaperLib.Beurling.primeCounting`. -/
theorem primeCounting_def (P : Set ℝ) (x : ℝ) :
    primeCounting P x = (P ∩ Set.Iic x).ncard := by rfl

@[simp, grind =]
theorem primeCounting_apply (P : Set ℝ) (x : ℝ) :
    primeCounting P x = (P ∩ Set.Iic x).ncard := by rfl

/-- The Beurling integer counting function $N_P(x) = \#\{\nu \in \mathbb{N}_P : \nu \le x\}$. -/
noncomputable def integerCounting (P : Set ℝ) (x : ℝ) : ℕ :=
  ((integers P : Set ℝ) ∩ Set.Iic x).ncard

/-- Definitional unfolding of `PaperLib.Beurling.integerCounting`. -/
theorem integerCounting_def (P : Set ℝ) (x : ℝ) :
    integerCounting P x = ((integers P : Set ℝ) ∩ Set.Iic x).ncard := by rfl

@[simp, grind =]
theorem integerCounting_apply (P : Set ℝ) (x : ℝ) :
    integerCounting P x = ((integers P : Set ℝ) ∩ Set.Iic x).ncard := by rfl

/-! ### Unique prime factorization and canonical enumeration -/

/-- The finitely supported exponent evaluation map $(P \to_0 \mathbb{N}) \to \mathbb{N}_P$
sending $e$ to $\prod_{p \in P} p^{e(p)}$. -/
noncomputable def factorizationMap (P : Set ℝ) (e : P →₀ ℕ) : integers P :=
  ⟨e.prod (fun p k ↦ p.val ^ k),
    Submonoid.prod_mem _ fun p _ ↦ Submonoid.pow_mem _ (subset_integers P p.property) _⟩

/-- Definitional unfolding of `PaperLib.Beurling.factorizationMap`. -/
theorem factorizationMap_def (P : Set ℝ) (e : P →₀ ℕ) :
    factorizationMap P e =
      ⟨e.prod (fun p k ↦ p.val ^ k),
        Submonoid.prod_mem _ fun p _ ↦ Submonoid.pow_mem _ (subset_integers P p.property) _⟩ := by
          rfl

@[simp, grind =]
theorem coe_factorizationMap (P : Set ℝ) (e : P →₀ ℕ) :
    (factorizationMap P e : ℝ) = e.prod (fun p k ↦ p.val ^ k) := by rfl

@[simp]
theorem factorizationMap_zero (P : Set ℝ) :
    factorizationMap P 0 = 1 := by
  ext; simp

/-- Additivity of `PaperLib.Beurling.factorizationMap` as a multiplicative homomorphism on
exponents. -/
theorem factorizationMap_add (P : Set ℝ) (e₁ e₂ : P →₀ ℕ) :
    factorizationMap P (e₁ + e₂) = factorizationMap P e₁ * factorizationMap P e₂ := by
  ext
  simp only [Submonoid.coe_mul, coe_factorizationMap]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Value of `PaperLib.Beurling.factorizationMap` on a single prime power `Finsupp.single p k`. -/
theorem factorizationMap_single (P : Set ℝ) (p : P) (k : ℕ) :
    (factorizationMap P (Finsupp.single p k) : ℝ) = p.val ^ k := by
  simp [coe_factorizationMap]

/-- Logarithm of a Beurling prime product $\prod_{p \in P} p^{e(p)}$ equals the linear combination
$\sum_{p \in P} e(p) \log p$. -/
theorem log_coe_factorizationMap {P : Set ℝ} (hP : IsPrimeSet P) (e : P →₀ ℕ) :
    Real.log (factorizationMap P e : ℝ) =
      e.sum (fun p k ↦ (k : ℚ) • Real.log p.val) := by
  simp only [coe_factorizationMap, Finsupp.prod, Finsupp.sum]
  rw [Real.log_prod (fun p _ ↦ pow_ne_zero _ (zero_lt_one.trans (hP.one_lt p.property)).ne')]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_pow, Rat.smul_def, Rat.cast_natCast]

/-- Unique prime factorization for Beurling integers: for any Beurling prime set $P$, the
evaluation map $e \mapsto \prod_{p \in P} p^{e(p)}$ is a multiplicative isomorphism from the
additive monoid `Multiplicative (P →₀ ℕ)` onto $\mathbb{N}_P$. -/
noncomputable def factorizationMulEquiv {P : Set ℝ} (hP : IsPrimeSet P) :
    Multiplicative (P →₀ ℕ) ≃* integers P := by
  let hom : Multiplicative (P →₀ ℕ) →* integers P :=
    { toFun := fun e ↦ factorizationMap P (Multiplicative.toAdd e)
      map_one' := factorizationMap_zero P
      map_mul' := fun x y ↦ factorizationMap_add P
        (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  refine MulEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro x y hxy
    apply Multiplicative.toAdd.injective
    have hlog : Real.log (factorizationMap P (Multiplicative.toAdd x) : ℝ) =
        Real.log (factorizationMap P (Multiplicative.toAdd y) : ℝ) :=
      congrArg (fun z : integers P ↦ Real.log z.val) hxy
    rw [log_coe_factorizationMap hP, log_coe_factorizationMap hP] at hlog
    let lx : P →₀ ℚ := (Multiplicative.toAdd x).mapRange Nat.cast Nat.cast_zero
    let ly : P →₀ ℚ := (Multiplicative.toAdd y).mapRange Nat.cast Nat.cast_zero
    have hlx : Finsupp.linearCombination ℚ (fun p : P ↦ Real.log p.val) lx =
        (Multiplicative.toAdd x).sum (fun p k ↦ (k : ℚ) • Real.log p.val) := by
      simp [lx, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
    have hly : Finsupp.linearCombination ℚ (fun p : P ↦ Real.log p.val) ly =
        (Multiplicative.toAdd y).sum (fun p k ↦ (k : ℚ) • Real.log p.val) := by
      simp [ly, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
    have heq_q : lx = ly := hP.linearIndependent_log (by rw [hlx, hly, hlog])
    ext p
    have hp : (lx p : ℚ) = ly p := congrArg (fun f : P →₀ ℚ ↦ f p) heq_q
    exact Nat.cast_injective hp
  · rintro ⟨x, hx⟩
    have hx' : x ∈ Submonoid.closure (Set.range (Subtype.val : P → ℝ)) := by
      simpa [Subtype.range_coe] using hx
    obtain ⟨e, rfl⟩ := Submonoid.exists_finsupp_of_mem_closure_range (Subtype.val : P → ℝ) x hx'
    exact ⟨Multiplicative.ofAdd e, rfl⟩

@[simp]
theorem coe_factorizationMulEquiv_apply {P : Set ℝ} (hP : IsPrimeSet P)
    (e : Multiplicative (P →₀ ℕ)) :
    (factorizationMulEquiv hP e : ℝ) =
      (Multiplicative.toAdd e).prod (fun p k ↦ p.val ^ k) := by rfl

@[simp]
theorem factorizationMulEquiv_symm_single {P : Set ℝ} (hP : IsPrimeSet P) (p : P) (k : ℕ) :
    Multiplicative.toAdd ((factorizationMulEquiv hP).symm
      ⟨p.val ^ k, Submonoid.pow_mem _ (subset_integers P p.property) k⟩) = Finsupp.single p k := by
  apply Multiplicative.ofAdd.injective
  apply (factorizationMulEquiv hP).injective
  ext
  simp [coe_factorizationMulEquiv_apply]

/-- Every Beurling prime set generates a countable Beurling integer submonoid. -/
theorem IsPrimeSet.countable_integers {P : Set ℝ} (hP : IsPrimeSet P) :
    (integers P : Set ℝ).Countable := by
  have : Countable P := hP.countable.to_subtype
  have : Countable (Multiplicative (P →₀ ℕ)) :=
    Countable.of_equiv (P →₀ ℕ) Multiplicative.toAdd.symm
  have : Countable (integers P) :=
    Countable.of_equiv (Multiplicative (P →₀ ℕ)) (factorizationMulEquiv hP).toEquiv
  exact Set.countable_coe_iff.mp inferInstance

private theorem one_le_prod_pow {P : Set ℝ} (hP : IsPrimeSet P) (e : P →₀ ℕ) (s : Finset P) :
    1 ≤ ∏ q ∈ s, q.val ^ e q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hP.one_lt a.property).le) ih

/-- Local finiteness of Beurling integers: for every Beurling prime set $P$ and every $x \in
\mathbb{R}$, $\mathbb{N}_P \cap (-\infty, x]$ is finite. -/
theorem finite_integers_inter_Iic {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    ((integers P : Set ℝ) ∩ Set.Iic x).Finite := by
  by_cases hx1 : x < 1
  · convert Set.finite_empty
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hy hyx
    linarith [hP.one_le_of_mem_integers hy]
  · push Not at hx1
    classical
    let F : Finset ℝ := (hP.finite_inter_Iic x).toFinset
    by_cases hF : F.Nonempty
    · let p₀ : ℝ := F.min' hF
      have hp₀_mem : p₀ ∈ P ∩ Set.Iic x := (hP.finite_inter_Iic x).mem_toFinset.mp (F.min'_mem hF)
      have hp₀_gt : 1 < p₀ := hP.one_lt hp₀_mem.1
      have hlog_pos : 0 < Real.log p₀ := Real.log_pos hp₀_gt
      let B : ℕ := ⌊Real.log x / Real.log p₀⌋₊ + 1
      let box : Finset (F → ℕ) := Fintype.piFinset (fun _ : F ↦ Finset.range B)
      let evalTuple : (F → ℕ) → ℝ := fun f ↦ ∏ q : F, q.val ^ f q
      refine (box.image evalTuple).finite_toSet.subset ?_
      rintro y ⟨hy, hyx⟩
      obtain ⟨e_mul, he_eq⟩ := (factorizationMulEquiv hP).surjective ⟨y, hy⟩
      let e : P →₀ ℕ := Multiplicative.toAdd e_mul
      have hy_prod : e.prod (fun p k ↦ p.val ^ k) = y := congrArg Subtype.val he_eq
      have hsupp_le : ∀ p ∈ e.support, p.val ∈ F := by
        intro p hp
        have hke_pos : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hp_le_prod : p.val ≤ e.prod (fun q k ↦ q.val ^ k) := by
          have hp_pow : p.val ≤ p.val ^ e p := le_self_pow₀ (hP.one_lt p.property).le hke_pos.ne'
          have hdvd : p.val ^ e p ≤ ∏ q ∈ e.support, q.val ^ e q := by
            rw [← Finset.mul_prod_erase e.support (fun q : P ↦ q.val ^ e q) hp]
            exact le_mul_of_one_le_right
              (pow_nonneg (zero_lt_one.trans (hP.one_lt p.property)).le _)
              (one_le_prod_pow hP e _)
          exact hp_pow.trans hdvd
        exact (hP.finite_inter_Iic x).mem_toFinset.mpr ⟨p.property,
          hp_le_prod.trans (hy_prod ▸ hyx)⟩
      let f : F → ℕ := fun q ↦
        e ⟨q.val, ((hP.finite_inter_Iic x).mem_toFinset.mp q.property).1⟩
      have hf_mem : f ∈ box := by
        rw [Fintype.mem_piFinset]
        intro q
        rw [Finset.mem_range]
        have hqP : q.val ∈ P := ((hP.finite_inter_Iic x).mem_toFinset.mp q.property).1
        have hpow_le : p₀ ^ f q ≤ x := by
          calc
            p₀ ^ f q ≤ q.val ^ f q :=
              pow_le_pow_left₀ (zero_lt_one.trans hp₀_gt).le (F.min'_le q.val q.property) (f q)
            _ ≤ e.prod (fun p k ↦ p.val ^ k) := by
              by_cases hfq : f q = 0
              · rw [hfq, pow_zero]
                exact one_le_prod_pow hP e e.support
              · rw [Finsupp.prod, ← Finset.mul_prod_erase e.support (fun p : P ↦ p.val ^ e p)
                  (Finsupp.mem_support_iff.mpr hfq)]
                exact le_mul_of_one_le_right
                  (pow_nonneg (zero_lt_one.trans (hP.one_lt hqP)).le _)
                  (one_le_prod_pow hP e _)
            _ = y := hy_prod
            _ ≤ x := hyx
        have hlog_le : (f q : ℝ) * Real.log p₀ ≤ Real.log x := by
          have h1 := Real.log_le_log (pow_pos (zero_lt_one.trans hp₀_gt) _) hpow_le
          rwa [Real.log_pow] at h1
        exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlog_pos).mpr hlog_le))
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨f, hf_mem, ?_⟩
      rw [← hy_prod, Finsupp.prod]
      symm
      let emb : F ↪ P :=
        ⟨fun q ↦ ⟨q.val, ((hP.finite_inter_Iic x).mem_toFinset.mp q.property).1⟩,
         fun q₁ q₂ h ↦ Subtype.ext (congrArg (Subtype.val : P → ℝ) h)⟩
      have hsub : e.support ⊆ Finset.univ.map emb := fun p hp ↦ by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
        exact ⟨⟨p.val, hsupp_le p hp⟩, rfl⟩
      rw [Finset.prod_subset hsub (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      exact Finset.prod_map Finset.univ emb (fun p : P ↦ p.val ^ e p)
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      refine (Set.finite_singleton (1 : ℝ)).subset ?_
      rintro y ⟨hy, hyx⟩
      obtain ⟨e_mul, he_eq⟩ := (factorizationMulEquiv hP).surjective ⟨y, hy⟩
      let e : P →₀ ℕ := Multiplicative.toAdd e_mul
      have hy_prod : e.prod (fun p k ↦ p.val ^ k) = y := congrArg Subtype.val he_eq
      have he0 : e = 0 := by
        ext p
        by_contra hne
        have hp_le : p.val ≤ y := by
          rw [← hy_prod, Finsupp.prod,
            ← Finset.mul_prod_erase e.support (fun q : P ↦ q.val ^ e q)
              (Finsupp.mem_support_iff.mpr hne)]
          calc
            p.val ≤ p.val ^ e p := le_self_pow₀ (hP.one_lt p.property).le hne
            _ ≤ p.val ^ e p * ∏ q ∈ e.support.erase p, q.val ^ e q :=
              le_mul_of_one_le_right (pow_nonneg (zero_lt_one.trans (hP.one_lt p.property)).le _)
                (one_le_prod_pow hP e _)
        have hpF : p.val ∈ F :=
          (hP.finite_inter_Iic x).mem_toFinset.mpr ⟨p.property, hp_le.trans hyx⟩
        rw [hF] at hpF
        exact Finset.notMem_empty _ hpF
      rw [Set.mem_singleton_iff, ← hy_prod, he0, Finsupp.prod_zero_index]

/-- When a Beurling prime set $P$ is nonempty, $\mathbb{N}_P$ is infinite (and unbounded above). -/
theorem infinite_integers {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    (integers P : Set ℝ).Infinite := by
  obtain ⟨p, hp⟩ := hne
  have hp1 : 1 < p := hP.one_lt hp
  have hinj : Function.Injective (fun k : ℕ ↦ p ^ k) := fun m n hmn ↦ by
    have hlog := congrArg Real.log hmn
    rw [Real.log_pow, Real.log_pow] at hlog
    exact Nat.cast_injective (mul_right_cancel₀ (Real.log_pos hp1).ne' hlog)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact Submonoid.pow_mem _ (subset_integers P hp) k

/-- The induced linear order on $\mathbb{N}_P$ is well-founded below for any Beurling prime set. -/
theorem wellFoundedLT_integers {P : Set ℝ} (hP : IsPrimeSet P) :
    WellFoundedLT (integers P) := by
  refine RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f ↦ ?_⟩
  have hf_anti : StrictAnti (fun n : ℕ ↦ (f n).val) := fun m n hmn ↦
    (RelEmbedding.map_rel_iff f).mpr hmn
  have hmem : ∀ n : ℕ, (f n).val ∈ (integers P : Set ℝ) ∩ Set.Iic (f 0).val := fun n ↦
    ⟨(f n).property, hf_anti.antitone (Nat.zero_le n)⟩
  exact (finite_integers_inter_Iic hP (f 0).val).not_infinite
    ((Set.infinite_range_of_injective hf_anti.injective).mono (Set.range_subset_iff.mpr hmem))

/-- Equivalence between `ℕ` and `integers P` induced by the strictly increasing enumeration of
$\mathbb{N}_P$. -/
noncomputable def integerOrderIsoNat {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    ℕ ≃o integers P :=
  orderIsoNatOfLocallyFinite (finite_integers_inter_Iic hP) (infinite_integers hP hne)

/-- The canonical strictly increasing enumeration $(\nu_n)_{n \in \mathbb{N}}$ of the Beurling
integers $\mathbb{N}_P$ for a nonempty Beurling prime set $P$. -/
noncomputable def integerSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) : ℝ :=
  (integerOrderIsoNat hP hne n).val

/-- Definitional unfolding of `PaperLib.Beurling.integerSeq`. -/
theorem integerSeq_def {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) :
    integerSeq hP hne n = (integerOrderIsoNat hP hne n).val := by rfl

@[simp]
theorem coe_integerOrderIsoNat_apply {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) :
    (integerOrderIsoNat hP hne n : ℝ) = integerSeq hP hne n := by rfl

/-- The Beurling integer enumeration $(\nu_n)_{n \in \mathbb{N}}$ is strictly increasing. -/
theorem integerSeq_strictMono {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    StrictMono (integerSeq hP hne) :=
  fun _ _ hmn ↦ (integerOrderIsoNat hP hne).strictMono hmn

/-- Every term $\nu_n$ of `integerSeq` belongs to $\mathbb{N}_P$. -/
theorem integerSeq_mem_integers {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) :
    integerSeq hP hne n ∈ integers P :=
  (integerOrderIsoNat hP hne n).property

/-- The range of `integerSeq` equals the Beurling integer set $\mathbb{N}_P$. -/
@[simp]
theorem range_integerSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    Set.range (integerSeq hP hne) = (integers P : Set ℝ) := by
  ext x
  simp only [Set.mem_range, integerSeq]
  refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ (integerOrderIsoNat hP hne n).property, fun hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := (integerOrderIsoNat hP hne).surjective ⟨x, hx⟩
  exact ⟨n, congrArg Subtype.val hn⟩

/-- The initial Beurling integer is $\nu_0 = 1$. -/
@[simp]
theorem integerSeq_zero {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    integerSeq hP hne 0 = 1 := by
  have h1 : 1 ≤ integerSeq hP hne 0 :=
    hP.one_le_of_mem_integers (integerSeq_mem_integers hP hne 0)
  have hmem : (1 : ℝ) ∈ Set.range (integerSeq hP hne) := by
    rw [range_integerSeq hP hne]
    exact one_mem_integers P
  obtain ⟨n, hn⟩ := hmem
  have hn0 : n = 0 := by
    by_contra hne0
    have hlt : integerSeq hP hne 0 < integerSeq hP hne n :=
      integerSeq_strictMono hP hne (Nat.pos_of_ne_zero hne0)
    linarith
  subst hn0
  exact hn

/-- Every term of `integerSeq` satisfies $1 \le \nu_n$. -/
theorem one_le_integerSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) :
    1 ≤ integerSeq hP hne n :=
  hP.one_le_of_mem_integers (integerSeq_mem_integers hP hne n)

/-- Every term of `integerSeq` is strictly positive. -/
theorem integerSeq_pos {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (n : ℕ) :
    0 < integerSeq hP hne n :=
  zero_lt_one.trans_le (one_le_integerSeq hP hne n)

/-- The Beurling integer enumeration diverges to $+\infty$. -/
theorem tendsto_integerSeq_atTop {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    Tendsto (integerSeq hP hne) atTop atTop :=
  tendsto_coe_orderIsoNatOfLocallyFinite (finite_integers_inter_Iic hP) (infinite_integers hP hne)

/-- Uniqueness of the strictly increasing enumeration of $\mathbb{N}_P$: any strictly increasing
sequence $\nu : \mathbb{N} \to \mathbb{R}$ with range $\mathbb{N}_P$ equals `integerSeq hP hne`. -/
theorem eq_integerSeq {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {ν : ℕ → ℝ} (hν_mono : StrictMono ν) (hν_range : Set.range ν = (integers P : Set ℝ)) :
    ν = integerSeq hP hne :=
  hν_mono.eq_of_range_eq (integerSeq_strictMono hP hne)
    (hν_range.trans (range_integerSeq hP hne).symm)

/-! ### Classical ordinary primes as a Beurling prime system -/

/-- The classical rational prime numbers embedded in $\mathbb{R}$:
$P_{\mathrm{ord}} = \{(p : \mathbb{R}) \mid p \text{ prime}\}$. -/
def ordinaryPrimeSet : Set ℝ :=
  Nat.cast '' {p : ℕ | p.Prime}

/-- Definitional unfolding of `PaperLib.Beurling.ordinaryPrimeSet`. -/
theorem ordinaryPrimeSet_def :
    ordinaryPrimeSet = Nat.cast '' {p : ℕ | p.Prime} := by rfl

@[grind =]
theorem mem_ordinaryPrimeSet_iff {x : ℝ} :
    x ∈ ordinaryPrimeSet ↔ ∃ p : ℕ, p.Prime ∧ (p : ℝ) = x := by rfl

/-- The rational prime $2$ belongs to `PaperLib.Beurling.ordinaryPrimeSet`. -/
theorem two_mem_ordinaryPrimeSet : (2 : ℝ) ∈ ordinaryPrimeSet :=
  ⟨2, Nat.prime_two, rfl⟩

/-- The set `PaperLib.Beurling.ordinaryPrimeSet` is nonempty. -/
theorem ordinaryPrimeSet_nonempty : ordinaryPrimeSet.Nonempty :=
  ⟨2, two_mem_ordinaryPrimeSet⟩

/-- The logarithms $\{\log p : p \text{ prime}\}$ of the rational primes are linearly independent
over $\mathbb{Z}$. -/
theorem linearIndependent_int_log_prime :
    LinearIndependent ℤ (fun p : {p : ℕ | p.Prime} ↦ Real.log (p.val : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hsum p₀ hp₀
  let posPart : {p : ℕ | p.Prime} → ℕ := fun p ↦ (g p).toNat
  let negPart : {p : ℕ | p.Prime} → ℕ := fun p ↦ (-g p).toNat
  have hg_split : ∀ p, g p = (posPart p : ℤ) - (negPart p : ℤ) := fun p ↦ by
    dsimp [posPart, negPart]
    omega
  have hlog_eq :
      Real.log ((∏ p ∈ s, p.val ^ posPart p : ℕ) : ℝ) =
        Real.log ((∏ p ∈ s, p.val ^ negPart p : ℕ) : ℝ) := by
    have hprod_ne : ∀ f : {p : ℕ | p.Prime} → ℕ, ∀ p ∈ s, ((p.val : ℝ) ^ f p) ≠ 0 :=
      fun f p _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
    push_cast
    rw [Real.log_prod (hprod_ne posPart), Real.log_prod (hprod_ne negPart)]
    simp only [Real.log_pow]
    have hdiff :
        (∑ p ∈ s, (posPart p : ℝ) * Real.log (p.val : ℝ)) -
          (∑ p ∈ s, (negPart p : ℝ) * Real.log (p.val : ℝ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      convert hsum using 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [zsmul_eq_mul, hg_split p, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
    exact sub_eq_zero.mp hdiff
  have hpos_prod : ∀ f : {p : ℕ | p.Prime} → ℕ, 0 < (∏ p ∈ s, p.val ^ f p : ℕ) :=
    fun f ↦ Finset.prod_pos fun p _ ↦ pow_pos p.property.pos _
  have hreal_eq :
      ((∏ p ∈ s, p.val ^ posPart p : ℕ) : ℝ) = ((∏ p ∈ s, p.val ^ negPart p : ℕ) : ℝ) :=
    Real.log_injOn_pos
      (Nat.cast_pos.mpr (hpos_prod posPart))
      (Nat.cast_pos.mpr (hpos_prod negPart)) hlog_eq
  have hnat_eq : (∏ p ∈ s, p.val ^ posPart p) = ∏ p ∈ s, p.val ^ negPart p :=
    Nat.cast_injective hreal_eq
  have hfact := congrArg (fun n : ℕ ↦ n.factorization p₀.val) hnat_eq
  have hne_term : ∀ f : {p : ℕ | p.Prime} → ℕ, ∀ p ∈ s, p.val ^ f p ≠ 0 :=
    fun f p _ ↦ pow_ne_zero _ p.property.ne_zero
  rw [Nat.factorization_prod_apply (hne_term posPart),
    Nat.factorization_prod_apply (hne_term negPart)] at hfact
  have heval : ∀ f : {p : ℕ | p.Prime} → ℕ,
      (∑ p ∈ s, (p.val ^ f p).factorization p₀.val) = f p₀ := fun f ↦ by
    rw [Finset.sum_eq_single p₀]
    · exact Nat.factorization_pow_self p₀.property
    · intro p _ hpne
      have hndvd : ¬ p₀.val ∣ p.val := fun hdvd ↦
        hpne (Subtype.ext ((p.property.dvd_iff_eq p₀.property.ne_one).mp hdvd))
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
    · intro hnot
      exact absurd hp₀ hnot
  rw [heval posPart, heval negPart] at hfact
  rw [hg_split p₀, hfact, sub_self]

/-- The logarithms $\{\log p : p \text{ prime}\}$ of the rational primes are linearly independent
over $\mathbb{Q}$. -/
theorem linearIndependent_rat_log_prime :
    LinearIndependent ℚ (fun p : {p : ℕ | p.Prime} ↦ Real.log (p.val : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hsum p₀ hp₀
  let D : ℕ := ∏ p ∈ s, (g p).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (g p).pos
  have hD_dvd : ∀ p ∈ s, (g p).den ∣ D := fun p hp ↦ Finset.dvd_prod_of_mem _ hp
  let c : {p : ℕ | p.Prime} → ℤ := fun p ↦
    if _ : p ∈ s then (g p).num * ((D / (g p).den : ℕ) : ℤ) else 0
  have hc_cast : ∀ p ∈ s, (c p : ℝ) = (D : ℝ) * (g p : ℝ) := by
    intro p hp
    have hcp : c p = (g p).num * ((D / (g p).den : ℕ) : ℤ) := dite_eq_left hp
    rw [hcp]
    have hdvd : (g p).den ∣ D := hD_dvd p hp
    have hmul : ((D / (g p).den : ℕ) : ℝ) * ((g p).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    have hden_ne : ((g p).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g p).den_nz
    calc
      ((g p).num : ℝ) * ((D / (g p).den : ℕ) : ℝ) =
          ((g p).num : ℝ) * ((D / (g p).den : ℕ) : ℝ) * ((g p).den : ℝ) / ((g p).den : ℝ) := by
        field_simp [hden_ne]
      _ = ((g p).num : ℝ) * (D : ℝ) / ((g p).den : ℝ) := by rw [mul_assoc, hmul]
      _ = (D : ℝ) * (((g p).num : ℝ) / ((g p).den : ℝ)) := by ring
  have hsum_int : ∑ p ∈ s, c p • Real.log (p.val : ℝ) = 0 := by
    have hmul0 : (D : ℝ) * (∑ p ∈ s, g p • Real.log (p.val : ℝ)) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul0
    convert hmul0 using 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [zsmul_eq_mul, hc_cast p hp, Rat.smul_def, mul_assoc]
  have hc0 : c p₀ = 0 :=
    linearIndependent_iff'.mp linearIndependent_int_log_prime s c hsum_int p₀ hp₀
  have hcp₀ : c p₀ = (g p₀).num * ((D / (g p₀).den : ℕ) : ℤ) := dite_eq_left hp₀
  rw [hcp₀] at hc0
  simp only [mul_eq_zero, Int.natCast_eq_zero] at hc0
  rcases hc0 with hnum0 | hdiv0
  · exact Rat.num_eq_zero.mp hnum0
  · exfalso
    have hdvd : (g p₀).den ∣ D := hD_dvd p₀ hp₀
    have hpos_div : 0 < D / (g p₀).den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (g p₀).pos
    omega

/-- The set $P_{\mathrm{ord}}$ of rational primes in $\mathbb{R}$ is a Beurling prime set. -/
theorem isPrimeSet_ordinaryPrimeSet : IsPrimeSet ordinaryPrimeSet := by
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact_mod_cast hp.one_lt
  · by_cases hx : x < 0
    · convert Set.finite_empty
      ext y
      simp only [Set.mem_inter_iff, mem_ordinaryPrimeSet_iff, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨p, _, rfl⟩ h1p hpx
      linarith [Nat.cast_nonneg (α := ℝ) p]
    · push Not at hx
      refine ((Finset.range (⌊x⌋₊ + 1)).image (Nat.cast : ℕ → ℝ)).finite_toSet.subset ?_
      rintro y ⟨⟨p, _, rfl⟩, _, hpx⟩
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨p, Nat.lt_succ_of_le (Nat.le_floor hpx), rfl⟩
  · let e : {p : ℕ | p.Prime} ≃ ordinaryPrimeSet :=
      Equiv.Set.image Nat.cast {p : ℕ | p.Prime} Nat.cast_injective
    have hcomp : (fun q : ordinaryPrimeSet ↦ Real.log q.val) ∘ e =
        fun p : {p : ℕ | p.Prime} ↦ Real.log (p.val : ℝ) := by
      ext p; rfl
    exact (linearIndependent_equiv e).mp (hcomp ▸ linearIndependent_rat_log_prime)

/-- The Beurling integers generated by $P_{\mathrm{ord}}$ are the positive natural numbers
$\{(n : \mathbb{R}) \mid n \ge 1\}$. -/
theorem integers_ordinaryPrimeSet_coe :
    (integers ordinaryPrimeSet : Set ℝ) = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = x} := by
  ext x
  simp only [SetLike.mem_coe, mem_integers_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨p, hp.one_le, rfl⟩
    | one => exact ⟨1, le_rfl, Nat.cast_one⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm1, rfl⟩ := ha
      obtain ⟨n, hn1, rfl⟩ := hb
      exact ⟨m * n, Nat.mul_pos hm1 hn1, by push_cast; rfl⟩
  · rintro ⟨n, hn1, rfl⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_lt_of_le hn1 with rfl | hn_gt
      · simp [(Submonoid.closure ordinaryPrimeSet).one_mem]
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn_gt.ne'
        have hdvd : p ∣ n := Nat.minFac_dvd n
        obtain ⟨k, hk⟩ := hdvd
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
          rw [hk0, mul_zero] at hk
          omega
        have hk_lt : k < n := by
          rw [hk]
          exact lt_mul_of_one_lt_left hk_pos hp.one_lt
        have hp_mem : (p : ℝ) ∈ Submonoid.closure ordinaryPrimeSet :=
          Submonoid.subset_closure ⟨p, hp, rfl⟩
        have hk_mem : (k : ℝ) ∈ Submonoid.closure ordinaryPrimeSet :=
          ih k hk_lt hk_pos
        rw [hk]
        simpa [Nat.cast_mul] using Submonoid.mul_mem _ hp_mem hk_mem

/-- The canonical Beurling integer enumeration for $P_{\mathrm{ord}}$ is $\nu_n = n + 1$. -/
@[simp]
theorem integerSeq_ordinaryPrimeSet (n : ℕ) :
    integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty n = (n : ℝ) + 1 := by
  have hmono : StrictMono (fun k : ℕ ↦ (k : ℝ) + 1) := fun a b hab ↦ by
    have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have hrange : Set.range (fun k : ℕ ↦ (k : ℝ) + 1) =
      (integers ordinaryPrimeSet : Set ℝ) := by
    rw [integers_ordinaryPrimeSet_coe]
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k + 1, Nat.le_add_left 1 k, by push_cast; rfl⟩
    · rintro ⟨m, hm1, rfl⟩
      exact ⟨m - 1, by
        have hm : m - 1 + 1 = m := Nat.sub_add_cancel hm1
        exact_mod_cast hm⟩
  have heq := eq_integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty hmono hrange
  exact congrFun heq.symm n

/-- For every real $x$, $\pi_{P_{\mathrm{ord}}}(x) = \pi(\lfloor x \rfloor_+)$ (which vanishes for
$x < 0$). -/
theorem primeCounting_ordinaryPrimeSet (x : ℝ) :
    primeCounting ordinaryPrimeSet x = Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCounting_def]
  by_cases hx : x < 0
  · have hemp : ordinaryPrimeSet ∩ Set.Iic x = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, mem_ordinaryPrimeSet_iff, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨p, _, rfl⟩ hpx
      linarith [Nat.cast_nonneg (α := ℝ) p]
    rw [hemp, Set.ncard_empty, Nat.floor_of_nonpos hx.le, Nat.primeCounting_zero]
  · push Not at hx
    have heq : ordinaryPrimeSet ∩ Set.Iic x =
        (Nat.cast : ℕ → ℝ) '' (Nat.primesLE ⌊x⌋₊ : Set ℕ) := by
      ext y
      simp only [Set.mem_inter_iff, mem_ordinaryPrimeSet_iff, Set.mem_Iic, Set.mem_image,
        Finset.mem_coe, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hpx⟩
        exact ⟨p, ⟨Nat.le_floor hpx, hp⟩, rfl⟩
      · rintro ⟨p, ⟨hp_le, hp⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx)⟩
    rw [heq, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      Nat.primesLE_card_eq_primeCounting]

/-- For every real $x \ge 0$, $N_{P_{\mathrm{ord}}}(x) = \lfloor x \rfloor_+$. -/
theorem integerCounting_ordinaryPrimeSet {x : ℝ} (hx : 0 ≤ x) :
    integerCounting ordinaryPrimeSet x = ⌊x⌋₊ := by
  rw [integerCounting_def, integers_ordinaryPrimeSet_coe]
  have heq : {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = y} ∩ Set.Iic x =
      (Nat.cast : ℕ → ℝ) '' (Finset.Icc 1 ⌊x⌋₊ : Set ℕ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_image, Finset.mem_coe,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨n, hn1, rfl⟩, hnx⟩
      exact ⟨n, ⟨hn1, Nat.le_floor hnx⟩, rfl⟩
    · rintro ⟨n, ⟨hn1, hnx⟩, rfl⟩
      exact ⟨⟨n, hn1, rfl⟩, (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx)⟩
  rw [heq, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
    Nat.card_Icc]
  omega

/-- For $x < 1$, $N_{P_{\mathrm{ord}}}(x) = 0$. -/
theorem integerCounting_ordinaryPrimeSet_of_lt_one {x : ℝ} (hx : x < 1) :
    integerCounting ordinaryPrimeSet x = 0 := by
  rw [integerCounting_def]
  have hemp : (integers ordinaryPrimeSet : Set ℝ) ∩ Set.Iic x = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iic, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hy hyx
    linarith [isPrimeSet_ordinaryPrimeSet.one_le_of_mem_integers hy]
  rw [hemp, Set.ncard_empty]

/-! ### Polynomial consecutive-gap condition and sub-semigroup inheritance -/

/-- A sequence $\nu : \mathbb{N} \to \mathbb{R}$ satisfies a polynomial consecutive-gap lower
bound with constants $c > 0$ and $C \in \mathbb{R}$ if $c > 0$, $\nu$ is strictly increasing with
$\nu_0 \ge 1$, and $\nu_{n+1} - \nu_n \ge c \nu_{n+1}^{-C}$ for every $n \in \mathbb{N}$. -/
structure HasPolyGap (ν : ℕ → ℝ) (c C : ℝ) : Prop where
  /-- Positivity of the multiplicative constant $c > 0$. -/
  c_pos : 0 < c
  /-- Strict monotonicity of the sequence $\nu$. -/
  strictMono : StrictMono ν
  /-- Lower bound $\nu_0 \ge 1$. -/
  one_le_zero : 1 ≤ ν 0
  /-- Consecutive gap lower bound $\nu_{n+1} - \nu_n \ge c \nu_{n+1}^{-C}$. -/
  gap_le : ∀ n : ℕ, c * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n

/-- Characterization of `PaperLib.Beurling.HasPolyGap` by its defining conditions. -/
@[grind =]
theorem hasPolyGap_iff {ν : ℕ → ℝ} {c C : ℝ} :
    HasPolyGap ν c C ↔
      0 < c ∧ StrictMono ν ∧ 1 ≤ ν 0 ∧
      ∀ n : ℕ, c * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n :=
  ⟨fun h ↦ ⟨h.c_pos, h.strictMono, h.one_le_zero, h.gap_le⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private theorem exists_pred_index_of_subset {P₁ P₂ : Set ℝ}
    (hP₁ : IsPrimeSet P₁) (hne₁ : P₁.Nonempty)
    (hP₂ : IsPrimeSet P₂) (hne₂ : P₂.Nonempty)
    (hsub : P₁ ⊆ P₂) (n : ℕ) :
    ∃ m : ℕ, integerSeq hP₂ hne₂ (m + 1) = integerSeq hP₁ hne₁ (n + 1) ∧
      integerSeq hP₁ hne₁ n ≤ integerSeq hP₂ hne₂ m := by
  have hsucc : integerSeq hP₁ hne₁ (n + 1) ∈ Set.range (integerSeq hP₂ hne₂) := by
    rw [range_integerSeq hP₂ hne₂]
    exact integers_mono hsub (integerSeq_mem_integers hP₁ hne₁ (n + 1))
  have hcurr : integerSeq hP₁ hne₁ n ∈ Set.range (integerSeq hP₂ hne₂) := by
    rw [range_integerSeq hP₂ hne₂]
    exact integers_mono hsub (integerSeq_mem_integers hP₁ hne₁ n)
  obtain ⟨k, hk⟩ := hsucc
  obtain ⟨j, hj⟩ := hcurr
  have hjk : j < k := (integerSeq_strictMono hP₂ hne₂).lt_iff_lt.mp (by
    rw [hj, hk]; exact integerSeq_strictMono hP₁ hne₁ (Nat.lt_succ_self n))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact ⟨m, hk, hj ▸ (integerSeq_strictMono hP₂ hne₂).monotone (Nat.le_of_lt_succ hjk)⟩

/-- Sub-semigroup gap inheritance: if $P_1 \subseteq P_2$ are nonempty Beurling prime sets whose
larger integer sequence satisfies `PaperLib.Beurling.HasPolyGap` with constants $c > 0$ and
$C \in \mathbb{R}$, then the Beurling integer sequence of $P_1$ inherits
`PaperLib.Beurling.HasPolyGap`
with the exact same constants $c, C$. -/
theorem HasPolyGap.of_subset {P₁ P₂ : Set ℝ}
    (hP₁ : IsPrimeSet P₁) (hne₁ : P₁.Nonempty)
    (hP₂ : IsPrimeSet P₂) (hne₂ : P₂.Nonempty)
    (hsub : P₁ ⊆ P₂) {c C : ℝ}
    (hgap : HasPolyGap (integerSeq hP₂ hne₂) c C) :
    HasPolyGap (integerSeq hP₁ hne₁) c C := by
  refine ⟨hgap.c_pos, integerSeq_strictMono hP₁ hne₁, one_le_integerSeq hP₁ hne₁ 0, fun n ↦ ?_⟩
  obtain ⟨m, hm_eq, hm_le⟩ := exists_pred_index_of_subset hP₁ hne₁ hP₂ hne₂ hsub n
  have hstep := hgap.gap_le m
  rw [hm_eq] at hstep
  linarith

/-- Sub-semigroup inheritance of logarithmic Bohr-type consecutive gaps
$\log \nu_{n+1} - \log \nu_n \ge c_1 \nu_{n+1}^{-c_2}$. -/
theorem log_gap_of_subset {P₁ P₂ : Set ℝ}
    (hP₁ : IsPrimeSet P₁) (hne₁ : P₁.Nonempty)
    (hP₂ : IsPrimeSet P₂) (hne₂ : P₂.Nonempty)
    (hsub : P₁ ⊆ P₂) {c₁ c₂ : ℝ}
    (hgap : ∀ n : ℕ,
      c₁ * (integerSeq hP₂ hne₂ (n + 1)) ^ (-c₂) ≤
        Real.log (integerSeq hP₂ hne₂ (n + 1)) - Real.log (integerSeq hP₂ hne₂ n)) :
    ∀ n : ℕ,
      c₁ * (integerSeq hP₁ hne₁ (n + 1)) ^ (-c₂) ≤
        Real.log (integerSeq hP₁ hne₁ (n + 1)) - Real.log (integerSeq hP₁ hne₁ n) := by
  intro n
  obtain ⟨m, hm_eq, hm_le⟩ := exists_pred_index_of_subset hP₁ hne₁ hP₂ hne₂ hsub n
  have hlog_le : Real.log (integerSeq hP₁ hne₁ n) ≤ Real.log (integerSeq hP₂ hne₂ m) :=
    Real.log_le_log (integerSeq_pos hP₁ hne₁ n) hm_le
  have hstep := hgap m
  rw [hm_eq] at hstep
  linarith

/-! ### Diophantine approximation by Beurling integers -/

/-- The set $R_P(x) \subseteq \mathbb{R}_{\ge 0}$ of positive exponents $r > 0$ admitting only
finitely many Beurling-integer fraction approximations $\lvert x - \mu / \nu \rvert < \nu^{-r}$
with $(\mu, \nu) \in \mathbb{N}_P \times \mathbb{N}_P$. -/
def approxExponentSet (P : Set ℝ) (x : ℝ) : Set ℝ≥0 :=
  {r : ℝ≥0 | 0 < r ∧
    {q : integers P × integers P |
      |x - (q.1 : ℝ) / (q.2 : ℝ)| < ((q.2 : ℝ)) ^ (-(r : ℝ))}.Finite}

theorem approxExponentSet_def (P : Set ℝ) (x : ℝ) :
    approxExponentSet P x =
      {r : ℝ≥0 | 0 < r ∧
        {q : integers P × integers P |
          |x - (q.1 : ℝ) / (q.2 : ℝ)| < ((q.2 : ℝ)) ^ (-(r : ℝ))}.Finite} := by rfl

@[simp, grind =]
theorem mem_approxExponentSet_iff {P : Set ℝ} {x : ℝ} {r : ℝ≥0} :
    r ∈ approxExponentSet P x ↔
      0 < r ∧
        {q : integers P × integers P |
          |x - (q.1 : ℝ) / (q.2 : ℝ)| < ((q.2 : ℝ)) ^ (-(r : ℝ))}.Finite := by rfl

/-- The Beurling irrationality measure $\mu_P(x) = \inf R_P(x) \in [0, \infty]$. -/
noncomputable def irrationalityMeasure (P : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  sInf ((ENNReal.ofNNReal) '' approxExponentSet P x)

theorem irrationalityMeasure_def (P : Set ℝ) (x : ℝ) :
    irrationalityMeasure P x = sInf ((ENNReal.ofNNReal) '' approxExponentSet P x) := by rfl

/-- Infimum characterization of the Beurling irrationality measure $\mu_P(x)$ over
`PaperLib.Beurling.approxExponentSet P x`. -/
theorem irrationalityMeasure_eq_iInf (P : Set ℝ) (x : ℝ) :
    irrationalityMeasure P x = ⨅ r ∈ approxExponentSet P x, (r : ℝ≥0∞) := by
  rw [irrationalityMeasure_def, sInf_image]

/-- Upward closure of $R_P(x)$ in $(0, \infty)$ when $P$ is a Beurling prime set: if $r_1 \le r_2$
and $r_1 \in R_P(x)$, then $r_2 \in R_P(x)$. -/
theorem IsPrimeSet.mem_approxExponentSet_of_le {P : Set ℝ} (hP : IsPrimeSet P) {x : ℝ}
    {r₁ r₂ : ℝ≥0} (hr₁ : r₁ ∈ approxExponentSet P x) (hle : r₁ ≤ r₂) :
    r₂ ∈ approxExponentSet P x := by
  refine ⟨hr₁.1.trans_le hle, hr₁.2.subset ?_⟩
  intro q hq
  have h1 : 1 ≤ (q.2 : ℝ) := hP.one_le_of_mem_integers q.2.property
  have hpow : ((q.2 : ℝ)) ^ (-(r₂ : ℝ)) ≤ ((q.2 : ℝ)) ^ (-(r₁ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (NNReal.coe_le_coe.mpr hle))
  exact lt_of_lt_of_le hq hpow

/-- Supremum characterization of the Beurling irrationality measure:
$\mu_P(x) = \sup\{r > 0 : \text{infinitely many } (\mu, \nu) \in \mathbb{N}_P^2 \text{ satisfy }
\lvert x - \mu / \nu \rvert < \nu^{-r}\}$. -/
theorem irrationalityMeasure_eq_sSup {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    irrationalityMeasure P x =
      sSup ((ENNReal.ofNNReal) ''
        {r : ℝ≥0 | 0 < r ∧
          {q : integers P × integers P |
            |x - (q.1 : ℝ) / (q.2 : ℝ)| < ((q.2 : ℝ)) ^ (-(r : ℝ))}.Infinite}) := by
  let S_inf : Set ℝ≥0 :=
    {r : ℝ≥0 | 0 < r ∧
      {q : integers P × integers P |
        |x - (q.1 : ℝ) / (q.2 : ℝ)| < ((q.2 : ℝ)) ^ (-(r : ℝ))}.Infinite}
  apply le_antisymm
  · refine le_of_forall_gt fun b hb ↦ ?_
    have hsup_ne_top : sSup ((ENNReal.ofNNReal) '' S_inf) ≠ ⊤ := ne_top_of_lt hb
    have hmem_a : ∃ a : ℝ≥0, sSup ((ENNReal.ofNNReal) '' S_inf) = (a : ℝ≥0∞) :=
      ⟨(sSup ((ENNReal.ofNNReal) '' S_inf)).toNNReal, (ENNReal.coe_toNNReal hsup_ne_top).symm⟩
    obtain ⟨a, ha⟩ := hmem_a
    rw [ha] at hb
    obtain ⟨r, har, hrb⟩ : ∃ r : ℝ≥0, a < r ∧ (r : ℝ≥0∞) < b := by
      rcases eq_or_ne b ⊤ with rfl | hb_top
      · exact ⟨a + 1, lt_add_one a, ENNReal.coe_lt_top⟩
      · lift b to ℝ≥0 using hb_top
        have hab : a < b := ENNReal.coe_lt_coe.mp hb
        exact ⟨(a + b) / 2, left_lt_add_div_two.mpr hab,
          ENNReal.coe_lt_coe.mpr (add_div_two_lt_right.mpr hab)⟩
    have hr_pos : 0 < r := (zero_le (a := a)).trans_lt har
    have hr_not_inf : r ∉ S_inf := by
      intro hr_mem
      have hle : (r : ℝ≥0∞) ≤ (a : ℝ≥0∞) := ha ▸ le_sSup ⟨r, hr_mem, rfl⟩
      exact not_lt_of_ge (ENNReal.coe_le_coe.mp hle) har
    have hr_fin : r ∈ approxExponentSet P x := by
      refine ⟨hr_pos, ?_⟩
      by_contra hinf
      exact hr_not_inf ⟨hr_pos, hinf⟩
    have hmeas_le : irrationalityMeasure P x ≤ (r : ℝ≥0∞) := by
      rw [irrationalityMeasure_def]
      exact sInf_le ⟨r, hr_fin, rfl⟩
    exact lt_of_le_of_lt hmeas_le hrb
  · rw [sSup_image, irrationalityMeasure_eq_iInf]
    refine iSup₂_le fun r₁ hr₁ ↦ le_iInf₂ fun r₂ hr₂ ↦ ?_
    by_contra! hgt
    have hlt : r₂ < r₁ := ENNReal.coe_lt_coe.mp hgt
    have hr₁_fin : r₁ ∈ approxExponentSet P x :=
      hP.mem_approxExponentSet_of_le hr₂ hlt.le
    exact hr₁.2 hr₁_fin.2

/-- Monotonicity of the Beurling irrationality measure in the prime set: if $P_1 \subseteq P_2$,
then $\mu_{P_1}(x) \le \mu_{P_2}(x)$. -/
theorem irrationalityMeasure_mono {P₁ P₂ : Set ℝ} (hsub : P₁ ⊆ P₂) (x : ℝ) :
    irrationalityMeasure P₁ x ≤ irrationalityMeasure P₂ x := by
  rw [irrationalityMeasure_def, irrationalityMeasure_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
  let incl : integers P₁ × integers P₁ → integers P₂ × integers P₂ :=
    fun q ↦ (⟨q.1.val, integers_mono hsub q.1.property⟩, ⟨q.2.val, integers_mono hsub q.2.property⟩)
  have hinj : Function.Injective incl := by
    rintro ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ h
    cases h
    rfl
  refine (hr.2.preimage hinj.injOn).subset ?_
  intro q hq
  exact hq

private theorem irrationalityMeasure_eq_zero_of_forall {P : Set ℝ} {x : ℝ}
    (hall : ∀ r : ℝ≥0, 0 < r → r ∈ approxExponentSet P x) :
    irrationalityMeasure P x = 0 := by
  apply le_antisymm _ (zero_le (a := irrationalityMeasure P x))
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨r, hr0, hrb⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < b := by
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact ⟨1, zero_lt_one, ENNReal.coe_lt_top⟩
    · lift b to ℝ≥0 using hb_top
      have hb_pos : 0 < b := ENNReal.coe_pos.mp hb
      exact ⟨b / 2, half_pos hb_pos, ENNReal.coe_lt_coe.mpr (NNReal.half_lt_self hb_pos.ne')⟩
  rw [irrationalityMeasure_def]
  exact lt_of_le_of_lt (sInf_le ⟨r, hall r hr0, rfl⟩) hrb

/-- For the empty Beurling prime set $\emptyset$, $\mu_\emptyset(x) = 0$ for every
$x \in \mathbb{R}$. -/
@[simp]
theorem irrationalityMeasure_empty (x : ℝ) :
    irrationalityMeasure (∅ : Set ℝ) x = 0 := by
  have : Subsingleton (integers (∅ : Set ℝ)) := ⟨fun a b ↦ Subtype.ext <| by
    have ha : a.val = 1 := by simpa [integers_empty, Submonoid.mem_bot] using a.property
    have hb : b.val = 1 := by simpa [integers_empty, Submonoid.mem_bot] using b.property
    rw [ha, hb]⟩
  exact irrationalityMeasure_eq_zero_of_forall fun r hr ↦ ⟨hr, Set.toFinite _⟩

/-- For any Beurling prime set $P$ and any strictly negative real $x < 0$, $\mu_P(x) = 0$. -/
theorem irrationalityMeasure_of_neg {P : Set ℝ} (hP : IsPrimeSet P) {x : ℝ} (hx : x < 0) :
    irrationalityMeasure P x = 0 := by
  refine irrationalityMeasure_eq_zero_of_forall fun r hr ↦ ⟨hr, ?_⟩
  have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hneg_pos : 0 < -x := neg_pos.mpr hx
  let B₂ : ℝ := (-x) ^ (-(1 / (r : ℝ)))
  let B₁ : ℝ := B₂ * (1 - x)
  let F₁ := (finite_integers_inter_Iic hP B₁).toFinset
  let F₂ := (finite_integers_inter_Iic hP B₂).toFinset
  have hsub :
      (fun q : integers P × integers P ↦ ((q.1 : ℝ), (q.2 : ℝ))) ''
        {q : integers P × integers P |
          |x - (q.1 : ℝ) / (q.2 : ℝ)| < ((q.2 : ℝ)) ^ (-(r : ℝ))} ⊆
        (F₁ : Set ℝ) ×ˢ (F₂ : Set ℝ) := by
    rintro _ ⟨⟨μ, ν⟩, hq, rfl⟩
    simp only [Set.mem_ofPred_eq] at hq
    have hμ_ge : 1 ≤ (μ : ℝ) := hP.one_le_of_mem_integers μ.property
    have hν_ge : 1 ≤ (ν : ℝ) := hP.one_le_of_mem_integers ν.property
    have hν_pos : 0 < (ν : ℝ) := zero_lt_one.trans_le hν_ge
    have hdiv_pos : 0 < (μ : ℝ) / (ν : ℝ) := div_pos (zero_lt_one.trans_le hμ_ge) hν_pos
    have habs : -x + (μ : ℝ) / (ν : ℝ) = |x - (μ : ℝ) / (ν : ℝ)| := by
      rw [abs_of_neg (by linarith)]; ring
    have hlt_pow : -x < ((ν : ℝ)) ^ (-(r : ℝ)) := by linarith
    have hpow_lt : ((ν : ℝ)) ^ (r : ℝ) < (-x)⁻¹ := by
      rw [Real.rpow_neg hν_pos.le] at hlt_pow
      exact (lt_inv_comm₀ hneg_pos (Real.rpow_pos_of_pos hν_pos (r : ℝ))).mp hlt_pow
    have hν_le : (ν : ℝ) ≤ B₂ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hν_pos (r : ℝ)).le hpow_lt.le
        (one_div_pos.mpr hr_real).le
      rw [← Real.rpow_mul hν_pos.le, mul_one_div_cancel hr_real.ne', Real.rpow_one] at h1
      have hinv : ((-x)⁻¹) ^ (1 / (r : ℝ)) = B₂ := by
        simp only [B₂, Real.rpow_neg hneg_pos.le, one_div]
        rw [Real.inv_rpow hneg_pos.le]
      exact h1.trans_eq hinv
    have hrpow_le_one : ((ν : ℝ)) ^ (-(r : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hν_ge (neg_nonpos.mpr hr_real.le)
    have hμ_le : (μ : ℝ) ≤ B₁ := by
      have hmul_le : (μ : ℝ) ≤ (ν : ℝ) * (1 - x) := by
        have := (div_le_iff₀ hν_pos).mp (by linarith : (μ : ℝ) / (ν : ℝ) ≤ 1 - x)
        linarith
      exact hmul_le.trans (mul_le_mul_of_nonneg_right hν_le (by linarith))
    exact ⟨(finite_integers_inter_Iic hP B₁).mem_toFinset.mpr ⟨μ.property, hμ_le⟩,
      (finite_integers_inter_Iic hP B₂).mem_toFinset.mpr ⟨ν.property, hν_le⟩⟩
  have hinj : Function.Injective
      (fun q : integers P × integers P ↦ ((q.1 : ℝ), (q.2 : ℝ))) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  exact ((F₁.product F₂).finite_toSet.subset (by simpa using hsub)).of_finite_image hinj.injOn

/-- Unreduced Beurling-rational pole: if $P$ is a nonempty Beurling prime set and
$\mu_0, \nu_0 \in \mathbb{N}_P$, then $\mu_P(\mu_0 / \nu_0) = \infty$. -/
theorem irrationalityMeasure_div_eq_top {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {μ₀ ν₀ : ℝ} (hμ₀ : μ₀ ∈ integers P) (hν₀ : ν₀ ∈ integers P) :
    irrationalityMeasure P (μ₀ / ν₀) = ⊤ := by
  obtain ⟨p, hp⟩ := hne
  have hp1 : 1 < p := hP.one_lt hp
  have hp_mem : p ∈ integers P := subset_integers P hp
  have hν₀_pos : 0 < ν₀ := hP.pos_of_mem_integers hν₀
  have hemp : approxExponentSet P (μ₀ / ν₀) = ∅ := by
    ext r
    simp only [mem_approxExponentSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hfin
    let fam : ℕ → integers P × integers P := fun k ↦
      (⟨p ^ k * μ₀, Submonoid.mul_mem _ (Submonoid.pow_mem _ hp_mem k) hμ₀⟩,
       ⟨p ^ k * ν₀, Submonoid.mul_mem _ (Submonoid.pow_mem _ hp_mem k) hν₀⟩)
    have hinj : Function.Injective fam := by
      intro m n hmn
      have h2 : p ^ m * ν₀ = p ^ n * ν₀ := congrArg (fun q ↦ (q.2 : ℝ)) hmn
      have hpow : p ^ m = p ^ n := mul_right_cancel₀ hν₀_pos.ne' h2
      have hlog := congrArg Real.log hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      exact Nat.cast_injective (mul_right_cancel₀ (Real.log_pos hp1).ne' hlog)
    have hmem : ∀ k : ℕ,
        |μ₀ / ν₀ - ((fam k).1 : ℝ) / ((fam k).2 : ℝ)| <
          (((fam k).2 : ℝ)) ^ (-(r : ℝ)) := by
      intro k
      have hpk_pos : 0 < p ^ k := pow_pos (zero_lt_one.trans hp1) k
      have hdiv_eq : (p ^ k * μ₀) / (p ^ k * ν₀) = μ₀ / ν₀ :=
        mul_div_mul_left μ₀ ν₀ hpk_pos.ne'
      simp only [fam, hdiv_eq, sub_self, abs_zero]
      exact Real.rpow_pos_of_pos (mul_pos hpk_pos hν₀_pos) _
    exact hfin.not_infinite
      ((Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hmem))
  rw [irrationalityMeasure_def, hemp, Set.image_empty, sInf_empty]

/-! ### Explicit domain-authentic witnesses -/

/-- Positive witness for `PaperLib.Beurling.IsPrimeSet`: the rational primes $P_{\mathrm{ord}}$ form
a
nonempty Beurling prime set. -/
theorem exists_isPrimeSet_nonempty : ∃ P : Set ℝ, P.Nonempty ∧ IsPrimeSet P :=
  ⟨ordinaryPrimeSet, ordinaryPrimeSet_nonempty, isPrimeSet_ordinaryPrimeSet⟩

/-- Negative witness for `PaperLib.Beurling.IsPrimeSet`: $\{2, 4\}$ violates $\mathbb{Q}$-linear
independence of logarithms since $2 \log 2 - \log 4 = 0$. -/
theorem not_isPrimeSet_two_four : ¬ IsPrimeSet ({2, 4} : Set ℝ) := by
  intro h
  have h24 : (2 : ℝ) ≠ 4 := by norm_num
  have h2 : (2 : ℝ) ∈ ({2, 4} : Set ℝ) := by simp
  have h4 : (4 : ℝ) ∈ ({2, 4} : Set ℝ) := by simp
  let p₂ : ({2, 4} : Set ℝ) := ⟨2, h2⟩
  let p₄ : ({2, 4} : Set ℝ) := ⟨4, h4⟩
  have hp_ne : p₂ ≠ p₄ := fun heq ↦ h24 (congrArg Subtype.val heq)
  let c : ({2, 4} : Set ℝ) →₀ ℚ := Finsupp.single p₂ 2 - Finsupp.single p₄ 1
  have hcomb : Finsupp.linearCombination ℚ (fun p : ({2, 4} : Set ℝ) ↦ Real.log p.val) c = 0 := by
    simp only [c, map_sub, Finsupp.linearCombination_single, p₂, p₄]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, Real.log_pow]
      norm_num
    rw [hlog4, one_smul, Rat.smul_def]
    norm_num
  have hc0 : c = 0 := h.linearIndependent_log (by rw [hcomb, map_zero])
  have hc_p2 : c p₂ = 0 := congrArg (fun f ↦ f p₂) hc0
  simp [c, hp_ne] at hc_p2

/-- Positive witness for `PaperLib.Beurling.IsPrimeSeq`: $q_n = (\mathrm{nth\;prime}\;n :
\mathbb{R})$ is a
Beurling prime sequence. -/
theorem isPrimeSeq_nth_prime :
    IsPrimeSeq (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Nat.cast_lt.mpr (Nat.nth_strictMono Nat.infinite_setOfPred_prime hmn)
  · have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    rw [h0]
    norm_num
  · refine tendsto_natCast_atTop_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn ↦ hn.trans ?_⟩
    have := Nat.add_two_le_nth_prime n
    omega
  · let emb : ℕ → {p : ℕ | p.Prime} := fun n ↦
      ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
    have hemb : Function.Injective emb := fun m n hmn ↦
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val hmn)
    exact linearIndependent_rat_log_prime.comp emb hemb

/-- Negative witness for `PaperLib.Beurling.IsPrimeSeq`: the geometric sequence $q_n = 2^{n+1}$ is
strictly
increasing with $q_0 > 1$ and $q_n \to \infty$, yet is not a Beurling prime sequence. -/
theorem not_isPrimeSeq_pow_two :
    ¬ IsPrimeSeq (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) := by
  intro h
  have hsub : ({2, 4} : Set ℝ) ⊆ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  exact not_isPrimeSet_two_four (h.isPrimeSet_range.mono hsub)

/-- Positive witness for `PaperLib.Beurling.HasPolyGap`: $\nu_n = n + 1$ satisfies `HasPolyGap` with
$c = 1$ and $C = 0$. -/
theorem hasPolyGap_ordinaryPrimeSet :
    HasPolyGap (integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty) 1 0 := by
  refine ⟨zero_lt_one,
    integerSeq_strictMono isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty,
    one_le_integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty 0, fun n ↦ ?_⟩
  simp [integerSeq_ordinaryPrimeSet]

/-- Negative witness for `PaperLib.Beurling.HasPolyGap`: the strictly increasing sequence
$\nu_n = 2 - 2^{-n}$ satisfies $\nu_0 = 1$ and $\nu_{n+1} - \nu_n = 2^{-(n+1)} \to 0$, so it fails
`HasPolyGap` for $c = 1, C = 0$. -/
theorem not_hasPolyGap_two_sub_inv_pow :
    ¬ HasPolyGap (fun n : ℕ ↦ 2 - (2 : ℝ) ^ (-(n : ℤ))) 1 0 := by
  intro h
  have hgap := h.gap_le 0
  norm_num at hgap

end PaperLib.Beurling
