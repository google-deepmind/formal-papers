module

public import PaperLib.FieldTheory.PurelyInseparable.ErshovDegree

import Mathlib.FieldTheory.Relrank
import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-!
# Intrinsic Imperfection Degree of a Field

This module defines the intrinsic imperfection degree $[K : K^p] \in \mathbb{N}_\infty$ of a field
$K$ of exponential characteristic $p$ over its Frobenius subfield $K^p$ (`Field.imperfectionDegree`)
together with the bound $[K : K^p] \le p^q$ (`Field.HasImperfectionDegreeAtMost`). It proves the
bridges to `Field.ershovDegree` ($[K : K^p] \le p^q \iff e(K) \le q$, $[K : K^p] = p^{e(K)}$ for
finite Ershov degree, and $[K : K^p] = \infty \iff e(K) = \infty$), characterizes perfection via
$[K : K^p] = 1$ and $e(K / K^p) = 0$, proves `ringExpChar` invariance, and evaluates explicit
witnesses on characteristic-zero fields, $\mathbb{F}_p$, and $\mathbb{F}_p(X)$.

## Main declarations

- `Field.imperfectionDegree`, `Field.imperfectionDegree_def`, `Field.HasImperfectionDegreeAtMost`,
  `Field.hasImperfectionDegreeAtMost_iff`: $[K : K^p] \in \mathbb{N}_\infty$ and $[K : K^p] \le p^q$
- `Field.finiteDimensional_frobeniusSubfield_of_adjoin_eq_top`,
  `Field.finrank_frobeniusSubfield_le_pow_of_adjoin_eq_top`, `Field.imperfectionDegree_eq_finrank`,
  `Field.hasImperfectionDegreeAtMost_of_adjoin_eq_top`: degree bounds from finite tuple generation.
- `Field.imperfectionDegree_eq_pow_of_isTuplePBasis`,
  `Field.imperfectionDegree_eq_pow_of_ershovDegree_eq_coe`,
  `Field.ershovDegree_le_of_hasImperfectionDegreeAtMost`,
  `Field.hasImperfectionDegreeAtMost_iff_ershovDegree_le`,
  `Field.imperfectionDegree_eq_top_iff_ershovDegree_eq_top`,
  `Field.imperfectionDegree_eq_pow_iff_ershovDegree_eq_coe`: bridges with `Field.ershovDegree`.
- `Field.rank_frobeniusSubfield_eq_one_iff_eq_top`, `Field.one_le_imperfectionDegree`,
  `Field.perfectField_iff_imperfectionDegree_eq_one`,
  `Field.perfectField_iff_imperfectionDegree_le_one`,
  `Field.exponent_frobeniusSubfield_eq_zero_iff_perfectField`,
  `Field.imperfectionDegree_ringExpChar`, `Field.hasImperfectionDegreeAtMost_ringExpChar_iff`:
  perfection via $[K : K^p] = 1$ and `IsPurelyInseparable.exponent`, and `ringExpChar` invariance.
- `Field.imperfectionDegree_one`, `Field.imperfectionDegree_zmod`,
  `Field.hasImperfectionDegreeAtMost_zmod`, `Field.imperfectionDegree_ratFunc_zmod`,
  `Field.hasImperfectionDegreeAtMost_ratFunc_zmod_one`,
  `Field.not_hasImperfectionDegreeAtMost_ratFunc_zmod_zero`: characteristic-zero, $\mathbb{F}_p$,
  and $\mathbb{F}_p(X)$ witnesses.

## References

* A. I. Plakosh, O. O. Pypka, *Dedekind Poisson Algebras over Arbitrary Fields*,
  arXiv:2609.13767 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Field

section ImperfectionDegree

namespace Field

/-- The intrinsic imperfection degree $[K : K^p] \in \mathbb{N}_\infty$ of a field $K$ of
exponential characteristic $p$ over its Frobenius subfield $K^p$ (`Field.frobeniusSubfield K p`). -/
noncomputable def imperfectionDegree (K : Type*) [Field K] (p : ℕ) [ExpChar K p] : ℕ∞ :=
  Cardinal.toENat (Module.rank (frobeniusSubfield K p) K)

/-- Definitional unfolding of `Field.imperfectionDegree K p` as the $\mathbb{N}_\infty$-valued
dimension of $K$ over `Field.frobeniusSubfield K p`. -/
theorem imperfectionDegree_def (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    imperfectionDegree K p = Cardinal.toENat (Module.rank (frobeniusSubfield K p) K) :=
  rfl

/-- Predicate asserting that a field $K$ of exponential characteristic $p$ has imperfection degree
at most $p^q$, i.e. $[K : K^p] \le p^q$ in $\mathbb{N}_\infty$. -/
def HasImperfectionDegreeAtMost (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ) : Prop :=
  imperfectionDegree K p ≤ ((p ^ q : ℕ) : ℕ∞)

/-- Unfolding characterization of `Field.HasImperfectionDegreeAtMost K p q` as $[K : K^p] \le p^q$
in $\mathbb{N}_\infty$. -/
@[simp, grind =]
theorem hasImperfectionDegreeAtMost_iff (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (q : ℕ) :
    HasImperfectionDegreeAtMost K p q ↔ imperfectionDegree K p ≤ ((p ^ q : ℕ) : ℕ∞) :=
  Iff.rfl

/-- If adjoining $m$ elements $b : \mathrm{Fin}\;m \to K$ to `Field.frobeniusSubfield K p` exhausts
$K$, then $K$ is finite-dimensional over $K^p$. -/
theorem finiteDimensional_frobeniusSubfield_of_adjoin_eq_top {K : Type*} [Field K] (p : ℕ)
    [ExpChar K p] {m : ℕ} (b : Fin m → K) (htop : frobeniusAdjoin K p (Set.range b) = ⊤) :
    FiniteDimensional (frobeniusSubfield K p) K := by
  have hfd : FiniteDimensional (frobeniusSubfield K p) (frobeniusAdjoin K p (Set.range b)) :=
    inferInstance
  rw [htop] at hfd
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

/-- If adjoining $m$ elements $b : \mathrm{Fin}\;m \to K$ to `Field.frobeniusSubfield K p` exhausts
$K$, then the finite extension degree $\dim_{K^p}(K)$ is at most $p^m$. -/
theorem finrank_frobeniusSubfield_le_pow_of_adjoin_eq_top {K : Type*} [Field K] (p : ℕ)
    [ExpChar K p] {m : ℕ} (b : Fin m → K) (htop : frobeniusAdjoin K p (Set.range b) = ⊤) :
    Module.finrank (frobeniusSubfield K p) K ≤ p ^ m := by
  have hle := finrank_frobeniusAdjoin_range_le_pow (F := K) (p := p) b
  rw [htop] at hle
  exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv.symm).trans_le hle

/-- When $K$ is finite-dimensional over its Frobenius subfield $K^p$, its $\mathbb{N}_\infty$-valued
imperfection degree equals `(Module.finrank (frobeniusSubfield K p) K : ℕ∞)`. -/
theorem imperfectionDegree_eq_finrank (K : Type*) [Field K] (p : ℕ) [ExpChar K p]
    [FiniteDimensional (frobeniusSubfield K p) K] :
    imperfectionDegree K p = (Module.finrank (frobeniusSubfield K p) K : ℕ∞) := by
  rw [imperfectionDegree_def, ← Module.finrank_eq_rank, map_natCast]

/-- If $K$ is generated over $K^p$ by an $m$-tuple $b : \mathrm{Fin}\;m \to K$ with $m \le q$, then
$[K : K^p] \le p^q$. -/
theorem hasImperfectionDegreeAtMost_of_adjoin_eq_top {K : Type*} [Field K] (p : ℕ) [ExpChar K p]
    {m q : ℕ} (hmq : m ≤ q) (b : Fin m → K) (htop : frobeniusAdjoin K p (Set.range b) = ⊤) :
    HasImperfectionDegreeAtMost K p q := by
  have : FiniteDimensional (frobeniusSubfield K p) K :=
    finiteDimensional_frobeniusSubfield_of_adjoin_eq_top p b htop
  rw [hasImperfectionDegreeAtMost_iff, imperfectionDegree_eq_finrank]
  exact WithTop.coe_le_coe.mpr ((finrank_frobeniusSubfield_le_pow_of_adjoin_eq_top p b htop).trans
    (Nat.pow_le_pow_right (expChar_pos K p) hmq))

/-- If $b : \mathrm{Fin}\;e \to K$ is a tuple $p$-basis of $K$, then $[K : K^p] = p^e$ in
$\mathbb{N}_\infty$. -/
theorem imperfectionDegree_eq_pow_of_isTuplePBasis {K : Type*} [Field K] {p e : ℕ} [ExpChar K p]
    {b : Fin e → K} (hb : IsTuplePBasis K p b) :
    imperfectionDegree K p = ((p ^ e : ℕ) : ℕ∞) := by
  have : FiniteDimensional (frobeniusSubfield K p) K :=
    finiteDimensional_frobeniusSubfield_of_adjoin_eq_top p b (isTuplePBasis_iff.mp hb).2
  rw [imperfectionDegree_eq_finrank, finrank_frobeniusSubfield_eq_pow_of_isTuplePBasis hb]

/-- If the Ershov degree of $K$ equals $(e : \mathbb{N}_\infty)$, then $[K : K^p] = p^e$. -/
theorem imperfectionDegree_eq_pow_of_ershovDegree_eq_coe {K : Type*} [Field K] {p e : ℕ}
    [ExpChar K p] (he : ershovDegree K p = (e : ℕ∞)) :
    imperfectionDegree K p = ((p ^ e : ℕ) : ℕ∞) := by
  obtain ⟨b, hb⟩ := (ershovDegree_eq_coe_iff e).mp he
  exact imperfectionDegree_eq_pow_of_isTuplePBasis hb

/-- If $[K : K^p] \le p^q$, then the Ershov degree satisfies $e(K) \le q$. -/
theorem ershovDegree_le_of_hasImperfectionDegreeAtMost {K : Type*} [Field K] {p q : ℕ}
    [ExpChar K p] (h : HasImperfectionDegreeAtMost K p q) :
    ershovDegree K p ≤ (q : ℕ∞) := by
  rw [hasImperfectionDegreeAtMost_iff, imperfectionDegree_def] at h
  have hrank : Module.rank (frobeniusSubfield K p) K ≤ ((p ^ q : ℕ) : Cardinal) :=
    Cardinal.toENat_le_natCast.mp h
  rw [ershovDegree_le_iff]
  rintro n ⟨b, hb⟩
  norm_cast
  rcases isPIndependent_iff.mp hb with ⟨hp1 | rfl, hli⟩
  · have hcard : ((p ^ n : ℕ) : Cardinal) ≤ Module.rank (frobeniusSubfield K p) K := by
      simpa [card_pMonomialIndex] using
        (hli.comp ULift.down ULift.down_injective).cardinal_le_rank
    exact (Nat.pow_le_pow_iff_right hp1).mp (Nat.cast_le.mp (hcard.trans hrank))
  · exact Nat.zero_le q

/-- Equivalence between the imperfection-degree bound $[K : K^p] \le p^q$ and the Ershov-degree
bound $e(K) \le q$. -/
@[grind =]
theorem hasImperfectionDegreeAtMost_iff_ershovDegree_le {K : Type*} [Field K] (p : ℕ)
    [ExpChar K p] (q : ℕ) :
    HasImperfectionDegreeAtMost K p q ↔ ershovDegree K p ≤ (q : ℕ∞) := by
  refine ⟨ershovDegree_le_of_hasImperfectionDegreeAtMost, fun hle ↦ ?_⟩
  cases h : ershovDegree K p with
  | top =>
    rw [h] at hle
    exact absurd (WithTop.top_le_iff.mp hle) WithTop.coe_ne_top
  | coe e =>
    rw [h] at hle
    rw [hasImperfectionDegreeAtMost_iff, imperfectionDegree_eq_pow_of_ershovDegree_eq_coe h]
    exact WithTop.coe_le_coe.mpr
      (Nat.pow_le_pow_right (expChar_pos K p) (WithTop.coe_le_coe.mp hle))

/-- The intrinsic imperfection degree $[K : K^p]$ is infinite if and only if the Ershov degree
$e(K)$ is infinite. -/
@[grind =]
theorem imperfectionDegree_eq_top_iff_ershovDegree_eq_top {K : Type*} [Field K] (p : ℕ)
    [ExpChar K p] :
    imperfectionDegree K p = ⊤ ↔ ershovDegree K p = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne
    cases h : ershovDegree K p with
    | top => exact hne h
    | coe e => exact WithTop.coe_ne_top (imperfectionDegree_eq_pow_of_ershovDegree_eq_coe h ▸ htop)
  · by_contra hne
    cases h : imperfectionDegree K p with
    | top => exact hne h
    | coe m =>
      have hrank : Module.rank (frobeniusSubfield K p) K ≤ (m : Cardinal) :=
        Cardinal.toENat_le_natCast.mp (imperfectionDegree_def K p ▸ h.le)
      obtain ⟨b, hb⟩ := (ershovDegree_eq_top_iff.mp htop) (m + 1)
      rcases isPIndependent_iff.mp hb with ⟨hp_or_zero, hli⟩
      have hp1 : 1 < p := hp_or_zero.resolve_right (Nat.succ_ne_zero m)
      have hcard : ((p ^ (m + 1) : ℕ) : Cardinal) ≤ Module.rank (frobeniusSubfield K p) K := by
        simpa [card_pMonomialIndex] using
          (hli.comp ULift.down ULift.down_injective).cardinal_le_rank
      have hpow : p ^ (m + 1) ≤ m := Nat.cast_le.mp (hcard.trans hrank)
      have hgt : m < p ^ (m + 1) :=
        (Nat.lt_pow_self hp1).trans_le (Nat.pow_le_pow_right hp1.pos (Nat.le_succ m))
      omega

/-- In prime characteristic $p$, $[K : K^p] = p^e$ in $\mathbb{N}_\infty$ if and only if the Ershov
degree $e(K)$ equals $(e : \mathbb{N}_\infty)$. -/
@[grind =]
theorem imperfectionDegree_eq_pow_iff_ershovDegree_eq_coe {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [ExpChar K p] (e : ℕ) :
    imperfectionDegree K p = ((p ^ e : ℕ) : ℕ∞) ↔ ershovDegree K p = (e : ℕ∞) := by
  refine ⟨fun himp ↦ ?_, imperfectionDegree_eq_pow_of_ershovDegree_eq_coe⟩
  cases h : ershovDegree K p with
  | top =>
    rw [(imperfectionDegree_eq_top_iff_ershovDegree_eq_top p).mpr h] at himp
    exact False.elim (WithTop.top_ne_coe himp)
  | coe d =>
    rw [imperfectionDegree_eq_pow_of_ershovDegree_eq_coe h] at himp
    exact congrArg Nat.cast
      (Nat.pow_right_injective (Fact.out : p.Prime).two_le (WithTop.coe_inj.mp himp))

/-- For any field $K$ of exponential characteristic $p$, the cardinal dimension of $K$ over its
Frobenius subfield $K^p$ equals $1$ if and only if $K^p = \top$. -/
theorem rank_frobeniusSubfield_eq_one_iff_eq_top (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    Module.rank (frobeniusSubfield K p) K = 1 ↔ frobeniusSubfield K p = ⊤ := by
  rw [← Subfield.relrank_top_right, Subfield.relrank_eq_one_iff, top_le_iff]

/-- For any field $K$ of exponential characteristic $p$, $1 \le [K : K^p]$. -/
theorem one_le_imperfectionDegree (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    1 ≤ imperfectionDegree K p := by
  have h1 : (1 : Cardinal) ≤ Module.rank (frobeniusSubfield K p) K := by
    simpa using (LinearIndependent.of_subsingleton (R := frobeniusSubfield K p)
      (v := fun _ : PUnit ↦ (1 : K)) PUnit.unit one_ne_zero).cardinal_le_rank
  simpa [imperfectionDegree_def] using Cardinal.toENat.monotone' h1

/-- A field $K$ of exponential characteristic $p$ is perfect if and only if $[K : K^p] = 1$. -/
theorem perfectField_iff_imperfectionDegree_eq_one {K : Type*} [Field K] (p : ℕ) [ExpChar K p] :
    PerfectField K ↔ imperfectionDegree K p = 1 := by
  rw [imperfectionDegree_def, Cardinal.toENat_eq_one, rank_frobeniusSubfield_eq_one_iff_eq_top,
    frobeniusSubfield_eq_top_iff]
  refine ⟨fun _ ↦ ?_, fun hsurj ↦ ?_⟩
  · have : PerfectRing K p := PerfectField.toPerfectRing p
    exact surjective_frobenius K p
  · have : PerfectRing K p := PerfectRing.ofSurjective K p hsurj
    exact PerfectRing.toPerfectField K p

/-- A field $K$ of exponential characteristic $p$ is perfect if and only if $[K : K^p] \le 1$. -/
theorem perfectField_iff_imperfectionDegree_le_one {K : Type*} [Field K] (p : ℕ) [ExpChar K p] :
    PerfectField K ↔ imperfectionDegree K p ≤ 1 :=
  (perfectField_iff_imperfectionDegree_eq_one p).trans
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (one_le_imperfectionDegree K p)⟩

/-- For any field $K$ of exponential characteristic $p$, the inseparability exponent of $K$ over its
Frobenius subfield $K^p$ equals $0$ if and only if $K$ is perfect. -/
theorem exponent_frobeniusSubfield_eq_zero_iff_perfectField (K : Type*) [Field K] (p : ℕ)
    [ExpChar K p] :
    IsPurelyInseparable.exponent (frobeniusSubfield K p) K = 0 ↔ PerfectField K := by
  have : ExpChar (frobeniusSubfield K p) p := Subfield.expChar (frobeniusSubfield K p) p
  refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
  · have htop : frobeniusSubfield K p = ⊤ := by
      ext x
      simp only [Subfield.mem_top, iff_true]
      have hx := IsPurelyInseparable.exponent_def' (frobeniusSubfield K p) p x
      rw [h0, pow_zero, pow_one] at hx
      rcases hx with ⟨y, hy⟩
      exact hy ▸ y.property
    have : PerfectRing K p := PerfectRing.ofSurjective K p (frobeniusSubfield_eq_top_iff.mp htop)
    exact PerfectRing.toPerfectField K p
  · have : PerfectRing K p := PerfectField.toPerfectRing p
    have hrank : Module.rank (frobeniusSubfield K p) K = 1 :=
      (rank_frobeniusSubfield_eq_one_iff_eq_top K p).mpr
        (frobeniusSubfield_eq_top_iff.mpr (surjective_frobenius K p))
    have : FiniteDimensional (frobeniusSubfield K p) K := Module.finite_of_rank_eq_one hrank
    have hfin : Module.finrank (frobeniusSubfield K p) K ≤ p ^ 0 := by
      rw [Module.finrank_eq_of_rank_eq hrank, pow_zero]
    exact Nat.eq_zero_of_le_zero <|
      TauCeti.IsPurelyInseparable.exponent_le_of_finrank_le_pow (frobeniusSubfield K p) K p hfin

end Field

end ImperfectionDegree

section RingExpChar

namespace Field

/-- Invariance of `Field.imperfectionDegree` under identifying the exponential characteristic $p$
with `ringExpChar K`. -/
theorem imperfectionDegree_ringExpChar (K : Type*) [Field K] (p : ℕ) [ExpChar K p] :
    imperfectionDegree K (ringExpChar K) = imperfectionDegree K p := by
  have heq : ringExpChar K = p := ringExpChar.eq K p
  have hexp : ringExpChar.expChar K = heq ▸ ‹ExpChar K p› := Subsingleton.elim _ _
  cases heq
  cases hexp
  rfl

/-- Congruence of `Field.HasImperfectionDegreeAtMost` between `ringExpChar K` and any exponential
characteristic witness $p$. -/
theorem hasImperfectionDegreeAtMost_ringExpChar_iff (K : Type*) [Field K] (p : ℕ) [ExpChar K p]
    (q : ℕ) :
    HasImperfectionDegreeAtMost K (ringExpChar K) q ↔ HasImperfectionDegreeAtMost K p q := by
  have heq : ringExpChar K = p := ringExpChar.eq K p
  rw [hasImperfectionDegreeAtMost_iff, hasImperfectionDegreeAtMost_iff,
    imperfectionDegree_ringExpChar K p, heq]

end Field

end RingExpChar

section CharZero

namespace Field

/-- In characteristic zero (`ExpChar K 1`), the intrinsic imperfection degree $[K : K^1]$ equals
$1$. -/
@[simp, grind =]
theorem imperfectionDegree_one (K : Type*) [Field K] [ExpChar K 1] :
    imperfectionDegree K 1 = 1 := by
  simpa using imperfectionDegree_eq_pow_of_ershovDegree_eq_coe (ershovDegree_one K)

end Field

end CharZero

section RatFunc

namespace Field

/-- For every prime $p$, the finite prime field $\mathbb{F}_p$ has imperfection degree $1$. -/
@[simp, grind =]
theorem imperfectionDegree_zmod (p : ℕ) [Fact p.Prime] :
    imperfectionDegree (ZMod p) p = 1 :=
  (perfectField_iff_imperfectionDegree_eq_one p).mp inferInstance

/-- For every prime $p$ and $q \in \mathbb{N}$, $\mathbb{F}_p$ has imperfection degree at most
$p^q$. -/
theorem hasImperfectionDegreeAtMost_zmod (p : ℕ) [Fact p.Prime] (q : ℕ) :
    HasImperfectionDegreeAtMost (ZMod p) p q := by
  rw [hasImperfectionDegreeAtMost_iff, imperfectionDegree_zmod]
  exact WithTop.coe_le_coe.mpr (Nat.one_le_pow q p (Fact.out : p.Prime).pos)

/-- For every prime $p$, the rational function field $\mathbb{F}_p(X)$ has imperfection degree
$p$. -/
@[simp, grind =]
theorem imperfectionDegree_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    imperfectionDegree (RatFunc (ZMod p)) p = (p : ℕ∞) := by
  simpa [pow_one] using
    imperfectionDegree_eq_pow_of_ershovDegree_eq_coe (ershovDegree_ratFunc_zmod p)

/-- For every prime $p$, $\mathbb{F}_p(X)$ satisfies `Field.HasImperfectionDegreeAtMost` at degree
$q = 1$. -/
theorem hasImperfectionDegreeAtMost_ratFunc_zmod_one (p : ℕ) [Fact p.Prime] :
    HasImperfectionDegreeAtMost (RatFunc (ZMod p)) p 1 := by
  rw [hasImperfectionDegreeAtMost_iff, imperfectionDegree_ratFunc_zmod, pow_one]

/-- For every prime $p$, $\mathbb{F}_p(X)$ does not satisfy `Field.HasImperfectionDegreeAtMost` at
degree $q = 0$. -/
theorem not_hasImperfectionDegreeAtMost_ratFunc_zmod_zero (p : ℕ) [Fact p.Prime] :
    ¬ HasImperfectionDegreeAtMost (RatFunc (ZMod p)) p 0 := by
  rw [hasImperfectionDegreeAtMost_iff, imperfectionDegree_ratFunc_zmod, pow_zero, Nat.cast_one]
  exact not_le.mpr (WithTop.coe_lt_coe.mpr (Fact.out : p.Prime).one_lt)

end Field

end RatFunc
