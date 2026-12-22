module

public import PaperLib.RingTheory.UnimodularRow.AlmostStableRange
public import PaperLib.RingTheory.UnimodularRow.BassStableRange
public import Mathlib.RingTheory.Bezout

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Almost Stable Range One and Quotients of Bézout Domains

This module provides compatibility aliases and supplementary quotient lemmas built on top of
`PaperLib.RingTheory.UnimodularRow.AlmostStableRange` (`Ring.HasStableRangeOneHalf`).
Specifically, `Ring.HasAlmostStableRangeOne` is defined as an abbreviation for
`Ring.HasStableRangeOneHalf`, and all quotient characterizations, permanence results, and Bézout
domain quotient corollaries factor directly through `AlmostStableRange` under standard Lean axioms.

## Main declarations

- **Quotient divisibility lemma**:
  `Ideal.Quotient.exists_dvd_of_dvd_mk`.
- **Almost stable range one (`Ring.HasAlmostStableRangeOne`)**:
  `Ring.HasAlmostStableRangeOne`, `Ring.HasAlmostStableRangeOne.exists_isCoprime_add_mul`,
  `Ring.hasAlmostStableRangeOne_iff`, `Ring.HasAlmostStableRangeOne.quotient_span`,
  `Ring.hasAlmostStableRangeOne_iff_forall_hasStableRangeOne_quotient`,
  `Ring.HasAlmostStableRangeOne.of_hasStableRangeOne`,
  `Ring.HasAlmostStableRangeOne.of_surjective`, `Ring.hasAlmostStableRangeOne_congr`,
  `Ring.HasAlmostStableRangeOne.hasStableRange_two`.
- **Principal ideal domains, witnesses, and stable-range-one association**:
  `Ring.HasAlmostStableRangeOne.of_isPrincipalIdealRing_isDomain`,
  `Ring.hasAlmostStableRangeOne_int`, `Ring.not_hasAlmostStableRangeOne_int_poly`,
  `Ring.HasStableRangeOne.associated_of_dvd_of_dvd`,
  `Ring.HasStableRangeOne.associated_iff_dvd_and_dvd`.
- **Unit-GCD factorization and annihilators in quotients of Bézout domains**:
  `IsBezout.exists_isUnit_quotient_gcd_mul`,
  `IsBezout.annihilator_mk_span_singleton_of_span_eq`,
  `IsBezout.annihilator_mk_span_singleton`.

## References

* V. A. Bovdi, V. P. Shchedryk, *Generating solutions of a linear equation and structure of
  elements of the Zelisko group II*, arXiv:2201.02817 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### Quotient divisibility lifting -/

namespace Ideal.Quotient

/-- Any divisibility relation $\overline{a} \mid \overline{b}$ in a quotient ring $R / I$ lifts to
a representative $b' \in R$ congruent to $b$ modulo $I$ such that $a \mid b'$ in $R$. -/
theorem exists_dvd_of_dvd_mk {R : Type u} [CommRing R] (I : Ideal R) {a b : R}
    (h : Ideal.Quotient.mk I a ∣ Ideal.Quotient.mk I b) :
    ∃ b' : R, Ideal.Quotient.mk I b' = Ideal.Quotient.mk I b ∧ a ∣ b' := by
  rcases h with ⟨q, hq⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a * c, by rw [map_mul, hq], dvd_mul_right a c⟩

end Ideal.Quotient

/-! ### Almost stable range one, quotient characterization, and permanence -/

namespace Ring

/-- A commutative ring $R$ has **almost stable range one** (stable range $1.5$): canonical alias
for `Ring.HasStableRangeOneHalf`. -/
abbrev HasAlmostStableRangeOne (R : Type u) [CommRing R] : Prop :=
  HasStableRangeOneHalf R

/-- Every unimodular triple $(a, b, c) \in R^3$ with $c \neq 0$ admits $r \in R$ with
`IsCoprime (a + b * r) c`. -/
theorem HasAlmostStableRangeOne.exists_isCoprime_add_mul {R : Type u} [CommRing R]
    [HasAlmostStableRangeOne R] {a b c : R} (hc : c ≠ 0) (hs : Ideal.span {a, b, c} = ⊤) :
    ∃ r : R, IsCoprime (a + b * r) c := by
  obtain ⟨r, hr⟩ := HasStableRangeOneHalf.exists_ideal_span_pair_eq_top hc hs
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at hr
  exact ⟨r, hr⟩

/-- Unfolding characterization of `Ring.HasAlmostStableRangeOne`. -/
theorem hasAlmostStableRangeOne_iff {R : Type u} [CommRing R] :
    HasAlmostStableRangeOne R ↔
      ∀ {a b c : R}, c ≠ 0 → Ideal.span {a, b, c} = ⊤ → ∃ r : R, IsCoprime (a + b * r) c := by
  change HasStableRangeOneHalf R ↔ _
  rw [hasStableRangeOneHalf_iff]
  refine ⟨fun h a b c hc hs ↦ ?_, fun h a b c hc hs ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h hc hs
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at hr
    exact ⟨r, hr⟩
  · obtain ⟨r, hr⟩ := h hc hs
    exact ⟨r, by rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]; exact hr⟩

/-- If $R$ has almost stable range one and $c \in R$ is nonzero, then the quotient ring $R / (c)$
has Bass stable range one. -/
theorem HasAlmostStableRangeOne.quotient_span {R : Type u} [CommRing R]
    [HasAlmostStableRangeOne R] {c : R} (hc : c ≠ 0) :
    HasStableRangeOne (R ⧸ Ideal.span {c}) :=
  HasStableRangeOneHalf.hasStableRangeOne_quotient_span hc

/-- A commutative ring $R$ has almost stable range one if and only if $R / (c)$ has Bass stable
range one for every nonzero $c \in R$. -/
theorem hasAlmostStableRangeOne_iff_forall_hasStableRangeOne_quotient {R : Type u} [CommRing R] :
    HasAlmostStableRangeOne R ↔ ∀ c : R, c ≠ 0 → HasStableRangeOne (R ⧸ Ideal.span {c}) :=
  hasStableRangeOneHalf_iff_forall_quotient_span

/-- Every commutative ring of Bass stable range one has almost stable range one. -/
theorem HasAlmostStableRangeOne.of_hasStableRangeOne {R : Type u} [CommRing R]
    [HasStableRangeOne R] : HasAlmostStableRangeOne R :=
  HasStableRangeOneHalf.of_hasStableRangeOne

/-- Surjective ring homomorphisms preserve almost stable range one. -/
theorem HasAlmostStableRangeOne.of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [HasAlmostStableRangeOne R] (f : R →+* S) (hf : Function.Surjective f) :
    HasAlmostStableRangeOne S :=
  HasStableRangeOneHalf.of_surjective f hf

/-- Ring-isomorphic commutative rings simultaneously satisfy or fail almost stable range one. -/
theorem hasAlmostStableRangeOne_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : HasAlmostStableRangeOne R ↔ HasAlmostStableRangeOne S :=
  hasStableRangeOneHalf_congr e

/-- Every commutative ring of almost stable range one has Bass stable range at most $2$. -/
instance HasAlmostStableRangeOne.hasStableRange_two {R : Type u} [CommRing R]
    [HasAlmostStableRangeOne R] : HasStableRange 2 R :=
  HasStableRangeOneHalf.hasStableRange_two

/-! ### Principal ideal domains, witnesses, and stable-range-one association -/

/-- Every principal ideal domain has almost stable range one. -/
theorem HasAlmostStableRangeOne.of_isPrincipalIdealRing_isDomain {R : Type u} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] : HasAlmostStableRangeOne R :=
  HasStableRangeOneHalf.of_isPrincipalIdealRing_isDomain

/-- Concrete `[Nontrivial]` witness: the ring of integers $\mathbb{Z}$ has almost stable range
one (even though it fails Bass stable range one). -/
theorem hasAlmostStableRangeOne_int : HasAlmostStableRangeOne ℤ :=
  hasStableRangeOneHalf_int

/-- Concrete negative witness: the polynomial ring $\mathbb{Z}[X]$ does not have almost stable
range one, because $(2, 5, X) = \mathbb{Z}[X]$ yet evaluating $2 + 5 r$ at $0$ can never produce a
unit in $\mathbb{Z}$. -/
theorem not_hasAlmostStableRangeOne_int_poly : ¬ HasAlmostStableRangeOne (Polynomial ℤ) := by
  intro h
  have hspan : Ideal.span {(2 : Polynomial ℤ), 5, Polynomial.X} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
    refine ⟨-2, 5, Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩, by ring⟩
  obtain ⟨r, u, v, huv⟩ :=
    HasAlmostStableRangeOne.exists_isCoprime_add_mul Polynomial.X_ne_zero hspan
  have heval := congrArg (Polynomial.evalRingHom (0 : ℤ)) huv
  simp only [map_add, map_mul, map_ofNat, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, mul_zero, add_zero] at heval
  have hunit : IsUnit (2 + 5 * Polynomial.eval 0 r) :=
    isUnit_iff_exists_inv'.mpr ⟨Polynomial.eval 0 u, heval⟩
  rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega

/-- **Mutual divisibility implies association under stable range one**: in any commutative ring
$R$ with `Ring.HasStableRangeOne R`, if $a \mid b$ and $b \mid a$, then $a$ and $b$ are
associated. -/
theorem HasStableRangeOne.associated_of_dvd_of_dvd {R : Type u} [CommRing R]
    [HasStableRangeOne R] {a b : R} (hab : a ∣ b) (hba : b ∣ a) : Associated a b := by
  rcases hab with ⟨x, rfl⟩
  rcases hba with ⟨y, hy⟩
  obtain ⟨r, hu⟩ :=
    HasStableRangeOne.exists_isUnit_add_mul (a := x) (b := 1 - y * x) (x := y) (by ring)
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨u, ?_⟩
  calc
    a * (u : R) = a * (x + r * (1 - y * x)) := by rw [hu_eq]
    _ = a * x + r * (a - (a * x) * y) := by ring
    _ = a * x := by rw [← hy, sub_self, mul_zero, add_zero]

/-- In any commutative ring $R$ with `Ring.HasStableRangeOne R`, two elements are associated if
and only if each divides the other. -/
theorem HasStableRangeOne.associated_iff_dvd_and_dvd {R : Type u} [CommRing R]
    [HasStableRangeOne R] {a b : R} : Associated a b ↔ a ∣ b ∧ b ∣ a :=
  ⟨fun h ↦ ⟨h.dvd, h.symm.dvd⟩,
    fun ⟨hab, hba⟩ ↦ HasStableRangeOne.associated_of_dvd_of_dvd hab hba⟩

end Ring

/-! ### Unit-GCD factorization and annihilators in quotients of Bézout domains -/

namespace IsBezout

/-- Over a Bézout domain $R$ with almost stable range one, for every nonzero $m \in R$ and every
$c \in R$, there exists $e \in R$ whose residue class modulo $(m)$ is a unit and satisfies
$\overline{c} = \overline{\gcd(c, m)} \cdot \overline{e}$ in $R / (m)$. -/
theorem exists_isUnit_quotient_gcd_mul {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm : m ≠ 0) (c : R) :
    ∃ e : R, IsUnit (Ideal.Quotient.mk (Ideal.span {m}) e) ∧
      Ideal.Quotient.mk (Ideal.span {m}) c =
        Ideal.Quotient.mk (Ideal.span {m}) (IsBezout.gcd c m) *
          Ideal.Quotient.mk (Ideal.span {m}) e := by
  obtain ⟨g, e, hspan, he_unit, hceq⟩ :=
    Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm c
  have hgcd_span : Ideal.span {IsBezout.gcd c m} = Ideal.span {g} :=
    (IsBezout.span_gcd c m).trans hspan
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hgcd_span
  let q := Ideal.Quotient.mk (Ideal.span {m})
  refine ⟨(u : R) * e, (Units.map q.toMonoidHom u).isUnit.mul he_unit, ?_⟩
  calc q c = q g * q e := hceq
    _ = q (IsBezout.gcd c m * (u : R)) * q e := by rw [hu]
    _ = q (IsBezout.gcd c m) * q ((u : R) * e) := by simp only [map_mul, mul_assoc]

/-- In the quotient $R / (m)$ of an integral domain $R$ ($m \neq 0$), if $(\mu) = (c, m)$ and
$\mu \alpha = m$, then the annihilator ideal of $\overline{c}$ in $R / (m)$ is generated by
$\overline{\alpha}$. -/
theorem annihilator_mk_span_singleton_of_span_eq {R : Type u} [CommRing R] [IsDomain R]
    {m : R} (hm : m ≠ 0) {c μ α : R}
    (hspan : Ideal.span {μ} = Ideal.span {c, m}) (hα : μ * α = m) :
    (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) c} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α} :=
  Ring.annihilator_quotient_span_eq_of_span_eq hm hspan.symm hα.symm

/-- In the quotient $R / (m)$ of a Bézout domain $R$ ($m \neq 0$), if
$\gcd(c, m) \cdot \alpha = m$, then the annihilator ideal of $\overline{c}$ in $R / (m)$ is
generated by $\overline{\alpha}$. -/
theorem annihilator_mk_span_singleton {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    {m : R} (hm : m ≠ 0) (c α : R) (hα : IsBezout.gcd c m * α = m) :
    (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) c} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α} :=
  annihilator_mk_span_singleton_of_span_eq hm (IsBezout.span_gcd c m) hα

end IsBezout
