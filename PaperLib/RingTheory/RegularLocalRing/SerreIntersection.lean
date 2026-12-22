/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.CohenMacaulay.Basic

import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Catenary Complementarity and Serre's Intersection Inequality

This module develops catenary dimension complementarity `Ideal.IsCatenaryComplementary`
($\mathrm{ht}_B(I) + \dim(B/I) = \dim B$ in `WithBot ℕ∞`) and Serre's schematic intersection
dimension bounds on commutative rings, Cohen–Macaulay and regular local rings, and integral
extensions, building directly on `TauCeti.RingTheory.KrullDimension.Quotient`,
`TauCeti.RingTheory.KrullDimension.Integral`, `TauCeti.RingTheory.CohenMacaulay.Height`, and
`TauCeti.RingTheory.RegularLocalRing.CohenMacaulay`:

1. Catenary dimension complementarity (`Ideal.IsCatenaryComplementary`), invariance under ring
   equivalences, unconditional satisfaction for prime ideals in Cohen–Macaulay and regular local
   rings of arbitrary dimension, and the deduction of Serre's quotient intersection inequality
   $\dim(B/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le \dim(B/\mathfrak{r}) + \dim B$ from
   $\mathrm{ht}_B(\mathfrak{r}) \le \mathrm{ht}_B(\mathfrak{p}) + \mathrm{ht}_B(\mathfrak{q})$.
2. Going-up prime lifting, quotient Krull dimension preservation
   $\dim(R/\mathfrak{p}) = \dim(B/(\mathfrak{p} \cap B))$ along integral extensions, schematic
   intersection bounds $\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
   \dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + \dim B$, Nakayama local finiteness, and
   uniformizer avoidance at quotient dimension $1$.
3. Unconditional Serre intersection inequalities over regular local rings of Krull dimension at
   most $1$ and discrete valuation rings, together with concrete positive and negative witnesses.

## Main declarations

* `Ideal.IsCatenaryComplementary`, `Ideal.isCatenaryComplementary_def`,
  `Ideal.isCatenaryComplementary_iff`, `RingEquiv.isCatenaryComplementary_comap_iff`,
  `RingEquiv.isCatenaryComplementary_map_iff`: catenary dimension complementarity and invariance
  along ring isomorphisms.
* `Ideal.isCatenaryComplementary_of_isCohenMacaulay`,
  `Ideal.isCatenaryComplementary_of_isRegularLocalRing`, `Ideal.isCatenaryComplementary_bot`,
  `Ideal.isCatenaryComplementary_of_isDomain_of_ringKrullDim_le_one`,
  `Ideal.isCatenaryComplementary_of_isDiscreteValuationRing`: catenary complementarity in
  Cohen–Macaulay and regular local rings of arbitrary dimension and low-dimensional domains.
* `Ideal.ringKrullDim_quotient_add_le_of_isCatenaryComplementary`,
  `Ideal.ringKrullDim_quotient_add_le_of_isCohenMacaulay_of_height_le`,
  `Ideal.ringKrullDim_quotient_add_le_of_isRegularLocalRing_of_height_le`: Serre's quotient
  intersection dimension inequality from height subadditivity.
* `Ideal.ringKrullDim_quotient_eq_of_liesOver`,
  `Ideal.ringKrullDim_quotient_under_eq_of_isIntegral`,
  `Ideal.exists_prime_ge_liesOver_and_map_le_of_isIntegral`,
  `Ideal.ringKrullDim_quotient_le_ringKrullDim_quotient_sup_map_of_isIntegral`,
  `Ideal.ringKrullDim_quotient_sup_map_ge_of_serre_intersection`,
  `Ideal.ringKrullDim_quotient_sup_map_ge_of_isCatenaryComplementary`,
  `Ideal.ringKrullDim_quotient_sup_map_ge_of_isCohenMacaulay_of_height_le`,
  `Ideal.ringKrullDim_quotient_sup_map_ge_of_isRegularLocalRing_of_height_le`: going-up lifting and
  schematic intersection bounds for integral and module-finite algebras.
* `Submodule.eq_top_of_map_mkQ_eq_top_of_isLocalRing`,
  `Ideal.under_eq_bot_of_ringKrullDim_le_one_of_ringKrullDim_quotient_eq_one`,
  `Ideal.notMem_of_ringKrullDim_le_one_of_ringKrullDim_quotient_eq_one`: Nakayama local finiteness
  and uniformizer avoidance at quotient dimension $1$.
* `Ideal.height_le_one_of_ringKrullDim_le_one`,
  `Ideal.height_le_add_of_mem_minimalPrimes_sup_of_isRegularLocalRing`,
  `Ideal.ringKrullDim_quotient_add_le_of_isRegularLocalRing`,
  `Ideal.ringKrullDim_quotient_sup_map_ge_of_isRegularLocalRing`,
  `Ideal.ringKrullDim_quotient_sup_map_ge_of_isDiscreteValuationRing`: unconditional Serre
  intersection bounds in Krull dimension at most $1$.
* `Ideal.isCatenaryComplementary_of_isMaximal_of_ringKrullDim_eq_one`,
  `Ideal.not_isCatenaryComplementary_top`, `Ideal.isMaximal_prod_top_bot`,
  `Ideal.not_isCatenaryComplementary_prod_top_bot`, `Ideal.exists_isCatenaryComplementary`,
  `Ideal.exists_not_isCatenaryComplementary`: positive and negative witnesses.
-/

public section

/-! ### Catenary dimension complementarity and Serre's intersection inequality -/

section CatenaryAndSerreIntersection

variable {B : Type*} [CommRing B]

/-- An ideal $I$ of a commutative ring $B$ satisfies *catenary dimension complementarity* if
$\mathrm{ht}_B(I) + \dim(B/I) = \dim B$ in `WithBot ℕ∞`. -/
def Ideal.IsCatenaryComplementary (I : Ideal B) : Prop :=
  (I.height : WithBot ℕ∞) + ringKrullDim (B ⧸ I) = ringKrullDim B

lemma Ideal.isCatenaryComplementary_def (I : Ideal B) :
    I.IsCatenaryComplementary =
      ((I.height : WithBot ℕ∞) + ringKrullDim (B ⧸ I) = ringKrullDim B) :=
  (rfl)

@[simp, grind =]
lemma Ideal.isCatenaryComplementary_iff (I : Ideal B) :
    I.IsCatenaryComplementary ↔
      (I.height : WithBot ℕ∞) + ringKrullDim (B ⧸ I) = ringKrullDim B :=
  Iff.rfl

/-- Pulling back an ideal along a ring isomorphism $e : B \simeq^{+*} B'$ preserves catenary
dimension complementarity. -/
theorem RingEquiv.isCatenaryComplementary_comap_iff {B' : Type*} [CommRing B'] (e : B ≃+* B')
    (I : Ideal B') :
    (I.comap (e : B →+* B')).IsCatenaryComplementary ↔ I.IsCatenaryComplementary := by
  have hquot : _root_.ringKrullDim (B ⧸ I.comap (e : B →+* B')) = _root_.ringKrullDim (B' ⧸ I) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (I.comap (e : B →+* B')) I e
      (Ideal.map_comap_of_surjective (e : B →+* B') e.surjective I).symm)
  rw [Ideal.isCatenaryComplementary_iff, Ideal.isCatenaryComplementary_iff, e.height_comap, hquot,
    ringKrullDim_eq_of_ringEquiv e]

/-- Pushing forward an ideal along a ring isomorphism $e : B \simeq^{+*} B'$ preserves catenary
dimension complementarity. -/
theorem RingEquiv.isCatenaryComplementary_map_iff {B' : Type*} [CommRing B'] (e : B ≃+* B')
    (I : Ideal B) :
    (I.map (e : B →+* B')).IsCatenaryComplementary ↔ I.IsCatenaryComplementary := by
  rw [← Ideal.comap_symm e, e.symm.isCatenaryComplementary_comap_iff]

/-- Every prime ideal $\mathfrak{p}$ in a Cohen–Macaulay Noetherian local ring $B$ satisfies
catenary dimension complementarity $\mathrm{ht}_B(\mathfrak{p}) + \dim(B/\mathfrak{p}) =
\dim B$. -/
theorem Ideal.isCatenaryComplementary_of_isCohenMacaulay [IsLocalRing B] [IsNoetherianRing B]
    (hB : Module.IsCohenMacaulay B B) (p : Ideal B) [p.IsPrime] :
    p.IsCatenaryComplementary := by
  rw [Ideal.isCatenaryComplementary_iff]
  exact hB.height_add_ringKrullDim_quotient p

/-- Every prime ideal $\mathfrak{p}$ in a regular local ring $B$ (of arbitrary Krull dimension)
satisfies catenary dimension complementarity
$\mathrm{ht}_B(\mathfrak{p}) + \dim(B/\mathfrak{p}) = \dim B$. -/
theorem Ideal.isCatenaryComplementary_of_isRegularLocalRing [IsRegularLocalRing B]
    (p : Ideal B) [p.IsPrime] :
    p.IsCatenaryComplementary :=
  Ideal.isCatenaryComplementary_of_isCohenMacaulay TauCeti.IsRegularLocalRing.isCohenMacaulay p

/-- If ideals $\mathfrak{p}, \mathfrak{q}, \mathfrak{r}$ of a commutative ring $B$ satisfy
catenary dimension complementarity, $\mathrm{ht}_B(\mathfrak{r}) < \infty$, and
$\mathrm{ht}_B(\mathfrak{r}) \le \mathrm{ht}_B(\mathfrak{p}) + \mathrm{ht}_B(\mathfrak{q})$,
then $\dim(B/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le \dim(B/\mathfrak{r}) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_add_le_of_isCatenaryComplementary {p q r : Ideal B}
    (hp : p.IsCatenaryComplementary) (hq : q.IsCatenaryComplementary)
    (hr : r.IsCatenaryComplementary) (hr_ne_top : r.height ≠ ⊤)
    (hserre : r.height ≤ p.height + q.height) :
    ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q) ≤ ringKrullDim (B ⧸ r) + ringKrullDim B := by
  rw [Ideal.isCatenaryComplementary_iff] at hp hq hr
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hr_ne_top
  have h2 : ((n : ℕ∞) : WithBot ℕ∞) + (ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q)) ≤
      ((n : ℕ∞) : WithBot ℕ∞) + (ringKrullDim (B ⧸ r) + ringKrullDim B) := by
    calc ((n : ℕ∞) : WithBot ℕ∞) + (ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q))
        = (r.height : WithBot ℕ∞) + (ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q)) := by rw [hn]
      _ ≤ ((p.height + q.height : ℕ∞) : WithBot ℕ∞) +
            (ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q)) :=
          add_le_add_left (WithBot.coe_le_coe.mpr hserre) _
      _ = ((p.height : WithBot ℕ∞) + ringKrullDim (B ⧸ p)) +
            ((q.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q)) := by
          rw [WithBot.coe_add]
          abel
      _ = ((r.height : WithBot ℕ∞) + ringKrullDim (B ⧸ r)) + ringKrullDim B := by rw [hp, hq, hr]
      _ = ((n : ℕ∞) : WithBot ℕ∞) + (ringKrullDim (B ⧸ r) + ringKrullDim B) := by
          rw [← hn, add_assoc]
  generalize ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q) = x at h2
  generalize ringKrullDim (B ⧸ r) + ringKrullDim B = y at h2
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot =>
      rw [← WithBot.coe_add] at h2
      exact absurd h2 (by simp)
    | coe b =>
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h2
      exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_left (ENat.natCast_ne_top n)).mp h2)

/-- Over a Cohen–Macaulay Noetherian local ring $B$ (of arbitrary Krull dimension), if prime ideals
$\mathfrak{p}, \mathfrak{q}, \mathfrak{r} \in \mathrm{Spec}(B)$ satisfy
$\mathrm{ht}_B(\mathfrak{r}) \le \mathrm{ht}_B(\mathfrak{p}) + \mathrm{ht}_B(\mathfrak{q})$,
then $\dim(B/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le \dim(B/\mathfrak{r}) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_add_le_of_isCohenMacaulay_of_height_le
    [IsLocalRing B] [IsNoetherianRing B] (hB : Module.IsCohenMacaulay B B)
    {p q r : Ideal B} [p.IsPrime] [q.IsPrime] [r.IsPrime]
    (hserre : r.height ≤ p.height + q.height) :
    ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q) ≤ ringKrullDim (B ⧸ r) + ringKrullDim B :=
  Ideal.ringKrullDim_quotient_add_le_of_isCatenaryComplementary
    (Ideal.isCatenaryComplementary_of_isCohenMacaulay hB p)
    (Ideal.isCatenaryComplementary_of_isCohenMacaulay hB q)
    (Ideal.isCatenaryComplementary_of_isCohenMacaulay hB r)
    (Ideal.height_lt_top (Ideal.IsPrime.ne_top ‹_›)).ne hserre

/-- Over a regular local ring $B$ (of arbitrary Krull dimension), if prime ideals
$\mathfrak{p}, \mathfrak{q}, \mathfrak{r} \in \mathrm{Spec}(B)$ satisfy
$\mathrm{ht}_B(\mathfrak{r}) \le \mathrm{ht}_B(\mathfrak{p}) + \mathrm{ht}_B(\mathfrak{q})$,
then $\dim(B/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le \dim(B/\mathfrak{r}) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_add_le_of_isRegularLocalRing_of_height_le
    [IsRegularLocalRing B] {p q r : Ideal B} [p.IsPrime] [q.IsPrime] [r.IsPrime]
    (hserre : r.height ≤ p.height + q.height) :
    ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q) ≤ ringKrullDim (B ⧸ r) + ringKrullDim B :=
  Ideal.ringKrullDim_quotient_add_le_of_isCohenMacaulay_of_height_le
    TauCeti.IsRegularLocalRing.isCohenMacaulay hserre

end CatenaryAndSerreIntersection

/-! ### Going-up lifting, schematic intersection bounds, Nakayama, and uniformizer avoidance -/

section GoingUpAndNakayamaIntersection

variable {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]

/-- If $R$ is an integral $B$-algebra and an ideal $\mathfrak{p}$ of $R$ lies over an ideal
$\mathfrak{q}$ of $B$, then $\dim(R/\mathfrak{p}) = \dim(B/\mathfrak{q})$. -/
theorem Ideal.ringKrullDim_quotient_eq_of_liesOver [Algebra.IsIntegral B R] (p : Ideal R)
    (q : Ideal B) [hlo : p.LiesOver q] : ringKrullDim (R ⧸ p) = ringKrullDim (B ⧸ q) := by
  have hq : q = p.under B := hlo.over
  subst hq
  have : FaithfulSMul (B ⧸ p.under B) (R ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective (B ⧸ p.under B) (R ⧸ p)).mpr
      Ideal.algebraMap_quotient_injective
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := B ⧸ p.under B) (S := R ⧸ p)

/-- If $R$ is an integral $B$-algebra and $\mathfrak{p}$ is an ideal of $R$, then
$\dim(R/\mathfrak{p}) = \dim(B/(\mathfrak{p} \cap B))$. -/
theorem Ideal.ringKrullDim_quotient_under_eq_of_isIntegral [Algebra.IsIntegral B R] (p : Ideal R) :
    ringKrullDim (R ⧸ p) = ringKrullDim (B ⧸ p.under B) :=
  Ideal.ringKrullDim_quotient_eq_of_liesOver p (p.under B)

/-- Let $R$ be an integral $B$-algebra, $\mathfrak{p} \in \mathrm{Spec}(R)$, and $\mathfrak{q},
\mathfrak{r}$ ideals of $B$ with $\mathfrak{r}$ prime such that $\mathfrak{p} \cap B \le
\mathfrak{r}$ and $\mathfrak{q} \le \mathfrak{r}$. Then there exists a prime ideal
$\mathfrak{r}_R$ of $R$ containing $\mathfrak{p}$, lying over $\mathfrak{r}$, and containing
$\mathfrak{p} \sqcup \mathfrak{q}R$. -/
theorem Ideal.exists_prime_ge_liesOver_and_map_le_of_isIntegral [Algebra.IsIntegral B R]
    {p : Ideal R} [p.IsPrime] {q r : Ideal B} [r.IsPrime] (hpr : p.under B ≤ r) (hqr : q ≤ r) :
    ∃ rR : Ideal R, p ≤ rR ∧ rR.IsPrime ∧ rR.under B = r ∧ p ⊔ q.map (algebraMap B R) ≤ rR := by
  obtain ⟨rR, hprR, hrRprime, hrRunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime r p hpr
  refine ⟨rR, hprR, hrRprime, hrRunder, sup_le hprR ?_⟩
  rw [Ideal.map_le_iff_le_comap]
  exact hqr.trans hrRunder.symm.le

/-- Let $R$ be an integral $B$-algebra, $\mathfrak{p} \in \mathrm{Spec}(R)$, and $\mathfrak{q},
\mathfrak{r}$ ideals of $B$ with $\mathfrak{r}$ prime such that $\mathfrak{p} \cap B \le
\mathfrak{r}$ and $\mathfrak{q} \le \mathfrak{r}$. Then
$\dim(B/\mathfrak{r}) \le \dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R))$. -/
theorem Ideal.ringKrullDim_quotient_le_ringKrullDim_quotient_sup_map_of_isIntegral
    [Algebra.IsIntegral B R] {p : Ideal R} [p.IsPrime] {q r : Ideal B} [r.IsPrime]
    (hpr : p.under B ≤ r) (hqr : q ≤ r) :
    ringKrullDim (B ⧸ r) ≤ ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) := by
  obtain ⟨rR, -, hrRprime, hrRunder, hsuple⟩ :=
    Ideal.exists_prime_ge_liesOver_and_map_le_of_isIntegral hpr hqr
  have : rR.LiesOver r := ⟨hrRunder.symm⟩
  rw [← Ideal.ringKrullDim_quotient_eq_of_liesOver rR r]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hsuple)
    (Ideal.Quotient.factor_surjective hsuple)

/-- If $R$ is an integral (in particular, module-finite) $B$-algebra, $\mathfrak{p} \in
\mathrm{Spec}(R)$, and $\mathfrak{q}, \mathfrak{r}$ are ideals of $B$ with $\mathfrak{r}$ prime
such that $\mathfrak{p} \cap B \le \mathfrak{r}$, $\mathfrak{q} \le \mathfrak{r}$, and
$\dim(B/(\mathfrak{p} \cap B)) + \dim(B/\mathfrak{q}) \le \dim(B/\mathfrak{r}) + \dim B$,
then $\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
\dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_sup_map_ge_of_serre_intersection [Algebra.IsIntegral B R]
    {p : Ideal R} [p.IsPrime] {q r : Ideal B} [r.IsPrime] (hpr : p.under B ≤ r) (hqr : q ≤ r)
    (hserre : ringKrullDim (B ⧸ p.under B) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (B ⧸ r) + ringKrullDim B) :
    ringKrullDim (R ⧸ p) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) + ringKrullDim B := by
  rw [Ideal.ringKrullDim_quotient_under_eq_of_isIntegral (B := B) p]
  exact hserre.trans (add_le_add_left
    (Ideal.ringKrullDim_quotient_le_ringKrullDim_quotient_sup_map_of_isIntegral hpr hqr) _)

/-- If $R$ is an integral (in particular, module-finite) $B$-algebra, $\mathfrak{p} \in
\mathrm{Spec}(R)$, and $\mathfrak{q}, \mathfrak{r}$ are ideals of $B$ with $\mathfrak{r}$ prime
such that $\mathfrak{p} \cap B \le \mathfrak{r}$, $\mathfrak{q} \le \mathfrak{r}$,
$\mathfrak{p} \cap B$, $\mathfrak{q}$, and $\mathfrak{r}$ satisfy catenary dimension
complementarity, $\mathrm{ht}_B(\mathfrak{r}) < \infty$, and $\mathrm{ht}_B(\mathfrak{r}) \le
\mathrm{ht}_B(\mathfrak{p} \cap B) + \mathrm{ht}_B(\mathfrak{q})$, then
$\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
\dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_sup_map_ge_of_isCatenaryComplementary [Algebra.IsIntegral B R]
    {p : Ideal R} [p.IsPrime] {q r : Ideal B} [r.IsPrime] (hpr : p.under B ≤ r) (hqr : q ≤ r)
    (hp : (p.under B).IsCatenaryComplementary) (hq : q.IsCatenaryComplementary)
    (hr : r.IsCatenaryComplementary) (hr_ne_top : r.height ≠ ⊤)
    (hserre : r.height ≤ (p.under B).height + q.height) :
    ringKrullDim (R ⧸ p) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) + ringKrullDim B :=
  Ideal.ringKrullDim_quotient_sup_map_ge_of_serre_intersection hpr hqr
    (Ideal.ringKrullDim_quotient_add_le_of_isCatenaryComplementary hp hq hr hr_ne_top hserre)

/-- Over a Cohen–Macaulay Noetherian local ring $B$ (of arbitrary Krull dimension) and an integral
(in particular, module-finite) $B$-algebra $R$, if $\mathfrak{p} \in \mathrm{Spec}(R)$ and
$\mathfrak{q}, \mathfrak{r} \in \mathrm{Spec}(B)$ satisfy $\mathfrak{p} \cap B \le \mathfrak{r}$,
$\mathfrak{q} \le \mathfrak{r}$, and $\mathrm{ht}_B(\mathfrak{r}) \le
\mathrm{ht}_B(\mathfrak{p} \cap B) + \mathrm{ht}_B(\mathfrak{q})$, then
$\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
\dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_sup_map_ge_of_isCohenMacaulay_of_height_le
    [IsLocalRing B] [IsNoetherianRing B] [Algebra.IsIntegral B R]
    (hB : Module.IsCohenMacaulay B B) {p : Ideal R} [p.IsPrime]
    {q r : Ideal B} [q.IsPrime] [r.IsPrime] (hpr : p.under B ≤ r) (hqr : q ≤ r)
    (hserre : r.height ≤ (p.under B).height + q.height) :
    ringKrullDim (R ⧸ p) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) + ringKrullDim B :=
  Ideal.ringKrullDim_quotient_sup_map_ge_of_serre_intersection hpr hqr
    (Ideal.ringKrullDim_quotient_add_le_of_isCohenMacaulay_of_height_le hB hserre)

/-- Over a regular local ring $B$ (of arbitrary Krull dimension) and an integral (in particular,
module-finite) $B$-algebra $R$, if $\mathfrak{p} \in \mathrm{Spec}(R)$ and $\mathfrak{q},
\mathfrak{r} \in \mathrm{Spec}(B)$ satisfy $\mathfrak{p} \cap B \le \mathfrak{r}$,
$\mathfrak{q} \le \mathfrak{r}$, and $\mathrm{ht}_B(\mathfrak{r}) \le
\mathrm{ht}_B(\mathfrak{p} \cap B) + \mathrm{ht}_B(\mathfrak{q})$, then
$\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
\dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_sup_map_ge_of_isRegularLocalRing_of_height_le
    [IsRegularLocalRing B] [Algebra.IsIntegral B R] {p : Ideal R} [p.IsPrime]
    {q r : Ideal B} [q.IsPrime] [r.IsPrime] (hpr : p.under B ≤ r) (hqr : q ≤ r)
    (hserre : r.height ≤ (p.under B).height + q.height) :
    ringKrullDim (R ⧸ p) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) + ringKrullDim B :=
  Ideal.ringKrullDim_quotient_sup_map_ge_of_isCohenMacaulay_of_height_le
    TauCeti.IsRegularLocalRing.isCohenMacaulay hpr hqr hserre

end GoingUpAndNakayamaIntersection

section NakayamaAndAvoidance

/-- **Nakayama's lemma for local rings**: if $R$ is a local commutative ring with maximal ideal
$\mathfrak{m}_R$, $M$ is a finitely generated $R$-module, and $N \subseteq M$ is a submodule whose
image in $M / \mathfrak{m}_R M$ equals $\top$, then $N = \top$. -/
theorem Submodule.eq_top_of_map_mkQ_eq_top_of_isLocalRing {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {N : Submodule R M}
    (hmap : Submodule.map (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ N = ⊤) :
    N = ⊤ := by
  have htop : Submodule.map (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ ⊤ = ⊤ := by
    rw [Submodule.map_mkQ_eq_top, sup_top_eq]
  have hjac : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  exact (Submodule.eq_of_map_mkQ_eq_map_mkQ_of_le_jacobson Module.Finite.fg_top
    hjac (htop.trans hmap.symm)).symm

/-- Let $\mathcal{O}$ be an integral domain of Krull dimension at most $1$ and $A$ an integral
$\mathcal{O}$-algebra. For any prime ideal $\mathfrak{q} \in \mathrm{Spec}(A)$ with
$\dim(A/\mathfrak{q}) = 1$, the contraction $\mathfrak{q} \cap \mathcal{O}$ equals $\bot$. -/
theorem Ideal.under_eq_bot_of_ringKrullDim_le_one_of_ringKrullDim_quotient_eq_one {O A : Type*}
    [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] [Algebra.IsIntegral O A] (q : Ideal A)
    [q.IsPrime] (hO : ringKrullDim O ≤ 1) (hq : ringKrullDim (A ⧸ q) = 1) :
    q.under O = ⊥ := by
  have hqunder : ringKrullDim (O ⧸ q.under O) = 1 := by
    rw [← Ideal.ringKrullDim_quotient_under_eq_of_isIntegral q, hq]
  have hle := (q.under O).height_add_ringKrullDim_quotient_le.trans hO
  rw [hqunder] at hle
  have hle' : (q.under O).height + 1 ≤ 1 := by exact_mod_cast hle
  have hht : (q.under O).height = 0 := by
    cases h : (q.under O).height with
    | top =>
      rw [h] at hle'
      simp at hle'
    | coe n =>
      rw [h] at hle'
      norm_cast at hle' ⊢
      omega
  have hmin : q.under O ∈ minimalPrimes O := Ideal.height_eq_zero_iff.mp hht
  exact le_bot_iff.mp (hmin.2 ⟨inferInstance, bot_le⟩ bot_le)

/-- Let $\mathcal{O}$ be an integral domain of Krull dimension at most $1$, $p \in \mathcal{O}$ a
nonzero element, and $A$ an integral $\mathcal{O}$-algebra. For any prime ideal $\mathfrak{q} \in
\mathrm{Spec}(A)$ with $\dim(A/\mathfrak{q}) = 1$, the image of $p$ in $A$ does not lie in
$\mathfrak{q}$. -/
theorem Ideal.notMem_of_ringKrullDim_le_one_of_ringKrullDim_quotient_eq_one {O A : Type*}
    [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] [Algebra.IsIntegral O A] (q : Ideal A)
    [q.IsPrime] (hO : ringKrullDim O ≤ 1) (hq : ringKrullDim (A ⧸ q) = 1) {p : O} (hp : p ≠ 0) :
    algebraMap O A p ∉ q := by
  intro hmem
  have hbot := Ideal.under_eq_bot_of_ringKrullDim_le_one_of_ringKrullDim_quotient_eq_one q hO hq
  have hp_under : p ∈ q.under O := hmem
  rw [hbot, Ideal.mem_bot] at hp_under
  exact hp hp_under

end NakayamaAndAvoidance

/-! ### Unconditional Serre intersection bounds in Krull dimension at most one -/

section DimensionLeOne

variable {B : Type*} [CommRing B]

/-- In a commutative ring $B$ of Krull dimension at most $1$, every prime ideal $\mathfrak{p}$ has
height at most $1$. -/
theorem Ideal.height_le_one_of_ringKrullDim_le_one (hB : ringKrullDim B ≤ 1)
    (p : Ideal B) [p.IsPrime] : p.height ≤ 1 := by
  have : Nontrivial (B ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
  have hle : (p.height : WithBot ℕ∞) ≤ 1 := by
    calc (p.height : WithBot ℕ∞) = (p.height : WithBot ℕ∞) + 0 := (add_zero _).symm
      _ ≤ (p.height : WithBot ℕ∞) + ringKrullDim (B ⧸ p) :=
        add_le_add_right ringKrullDim_nonneg_of_nontrivial _
      _ ≤ ringKrullDim B := p.height_add_ringKrullDim_quotient_le
      _ ≤ 1 := hB
  exact WithBot.coe_le_coe.mp hle

/-- In any integral domain $B$, the zero ideal $\bot$ satisfies catenary dimension
complementarity. -/
theorem Ideal.isCatenaryComplementary_bot [IsDomain B] :
    (⊥ : Ideal B).IsCatenaryComplementary := by
  rw [Ideal.isCatenaryComplementary_iff, Ideal.height_bot, WithBot.coe_zero, zero_add]
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B)

/-- In any integral domain $B$ of Krull dimension at most $1$, every prime ideal $\mathfrak{p}$
satisfies catenary dimension complementarity. -/
theorem Ideal.isCatenaryComplementary_of_isDomain_of_ringKrullDim_le_one [IsDomain B]
    (hB : ringKrullDim B ≤ 1) (p : Ideal B) [p.IsPrime] :
    p.IsCatenaryComplementary := by
  by_cases hp : p = ⊥
  · subst hp
    exact Ideal.isCatenaryComplementary_bot
  · rw [Ideal.isCatenaryComplementary_iff]
    have hp1 : (1 : ℕ∞) ≤ p.height := by
      rw [Order.one_le_iff_ne_zero, ne_eq, Ideal.height_eq_zero_iff]
      exact fun hmin ↦ hp (le_bot_iff.mp (hmin.2 ⟨inferInstance, bot_le⟩ bot_le))
    have : Nontrivial (B ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
    have hlow : (1 : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) + ringKrullDim (B ⧸ p) := by
      calc (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) + 0 := rfl
        _ ≤ (p.height : WithBot ℕ∞) + ringKrullDim (B ⧸ p) :=
          add_le_add (WithBot.coe_le_coe.mpr hp1) ringKrullDim_nonneg_of_nontrivial
    have hmid := p.height_add_ringKrullDim_quotient_le
    exact (le_antisymm (hmid.trans hB) hlow).trans (le_antisymm hB (hlow.trans hmid)).symm

/-- Over any discrete valuation ring $B$, every prime ideal $\mathfrak{p}$ satisfies catenary
dimension complementarity. -/
theorem Ideal.isCatenaryComplementary_of_isDiscreteValuationRing [IsDomain B]
    [IsDiscreteValuationRing B] (p : Ideal B) [p.IsPrime] :
    p.IsCatenaryComplementary :=
  Ideal.isCatenaryComplementary_of_isDomain_of_ringKrullDim_le_one
    (IsDiscreteValuationRing.ringKrullDim_eq_one B).le p

/-- **Serre's intersection height inequality in dimension at most $1$**: over a regular local ring
$B$ with $\dim B \le 1$, for any prime ideals $\mathfrak{p}, \mathfrak{q} \in \mathrm{Spec}(B)$
and any minimal prime $\mathfrak{r}$ over $\mathfrak{p} \sqcup \mathfrak{q}$,
$\mathrm{ht}_B(\mathfrak{r}) \le \mathrm{ht}_B(\mathfrak{p}) + \mathrm{ht}_B(\mathfrak{q})$. -/
theorem Ideal.height_le_add_of_mem_minimalPrimes_sup_of_isRegularLocalRing [IsRegularLocalRing B]
    (hB : ringKrullDim B ≤ 1) {p q r : Ideal B} [p.IsPrime] [q.IsPrime]
    (hr : r ∈ (p ⊔ q).minimalPrimes) :
    r.height ≤ p.height + q.height := by
  have : r.IsPrime := hr.1.1
  by_cases hp : p = ⊥
  · by_cases hq : q = ⊥
    · have hr_bot : r = ⊥ := by
        rw [hp, hq, bot_sup_eq] at hr
        exact le_bot_iff.mp (hr.2 ⟨inferInstance, bot_le⟩ bot_le)
      simp [hr_bot]
    · have hq1 : (1 : ℕ∞) ≤ q.height := by
        rw [Order.one_le_iff_ne_zero, ne_eq, Ideal.height_eq_zero_iff]
        exact fun hmin ↦ hq (le_bot_iff.mp (hmin.2 ⟨inferInstance, bot_le⟩ bot_le))
      exact (Ideal.height_le_one_of_ringKrullDim_le_one hB r).trans (hq1.trans le_add_self)
  · have hp1 : (1 : ℕ∞) ≤ p.height := by
      rw [Order.one_le_iff_ne_zero, ne_eq, Ideal.height_eq_zero_iff]
      exact fun hmin ↦ hp (le_bot_iff.mp (hmin.2 ⟨inferInstance, bot_le⟩ bot_le))
    exact (Ideal.height_le_one_of_ringKrullDim_le_one hB r).trans (hp1.trans le_self_add)

/-- Over a regular local ring $B$ with $\dim B \le 1$, for any prime ideals $\mathfrak{p},
\mathfrak{q} \in \mathrm{Spec}(B)$ and any minimal prime $\mathfrak{r}$ over $\mathfrak{p}
\sqcup \mathfrak{q}$,
$\dim(B/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le \dim(B/\mathfrak{r}) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_add_le_of_isRegularLocalRing [IsRegularLocalRing B]
    (hB : ringKrullDim B ≤ 1) {p q r : Ideal B} [p.IsPrime] [q.IsPrime]
    (hr : r ∈ (p ⊔ q).minimalPrimes) :
    ringKrullDim (B ⧸ p) + ringKrullDim (B ⧸ q) ≤ ringKrullDim (B ⧸ r) + ringKrullDim B := by
  have : r.IsPrime := hr.1.1
  exact Ideal.ringKrullDim_quotient_add_le_of_isRegularLocalRing_of_height_le
    (Ideal.height_le_add_of_mem_minimalPrimes_sup_of_isRegularLocalRing hB hr)

variable {R : Type*} [CommRing R] [Algebra B R]

/-- Over a regular local ring $B$ with $\dim B \le 1$, for any integral (in particular,
module-finite) $B$-algebra $R$, prime ideal $\mathfrak{p} \in \mathrm{Spec}(R)$, and prime ideal
$\mathfrak{q} \in \mathrm{Spec}(B)$, $\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
\dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + \dim B$. -/
theorem Ideal.ringKrullDim_quotient_sup_map_ge_of_isRegularLocalRing [IsRegularLocalRing B]
    [Algebra.IsIntegral B R] (hB : ringKrullDim B ≤ 1) (p : Ideal R) [p.IsPrime] (q : Ideal B)
    [q.IsPrime] :
    ringKrullDim (R ⧸ p) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) + ringKrullDim B := by
  have hp_le : p.under B ≤ IsLocalRing.maximalIdeal B :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  have hq_le : q ≤ IsLocalRing.maximalIdeal B :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨r, hr, -⟩ := Ideal.exists_minimalPrimes_le (sup_le hp_le hq_le)
  have : r.IsPrime := hr.1.1
  exact Ideal.ringKrullDim_quotient_sup_map_ge_of_serre_intersection
    (le_sup_left.trans hr.1.2) (le_sup_right.trans hr.1.2)
    (Ideal.ringKrullDim_quotient_add_le_of_isRegularLocalRing hB hr)

/-- Over a discrete valuation ring $B$, for any integral (in particular, module-finite) $B$-algebra
$R$, prime ideal $\mathfrak{p} \in \mathrm{Spec}(R)$, and prime ideal $\mathfrak{q} \in
\mathrm{Spec}(B)$,
$\dim(R/\mathfrak{p}) + \dim(B/\mathfrak{q}) \le
\dim(R/(\mathfrak{p} \sqcup \mathfrak{q}R)) + 1$. -/
theorem Ideal.ringKrullDim_quotient_sup_map_ge_of_isDiscreteValuationRing [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra.IsIntegral B R] (p : Ideal R) [p.IsPrime] (q : Ideal B)
    [q.IsPrime] :
    ringKrullDim (R ⧸ p) + ringKrullDim (B ⧸ q) ≤
      ringKrullDim (R ⧸ (p ⊔ q.map (algebraMap B R))) + 1 := by
  have hdim := IsDiscreteValuationRing.ringKrullDim_eq_one B
  simpa [hdim] using Ideal.ringKrullDim_quotient_sup_map_ge_of_isRegularLocalRing hdim.le p q

end DimensionLeOne

/-! ### Examples and non-examples of catenary dimension complementarity -/

section CatenaryComplementarityWitnesses

variable {B : Type*} [CommRing B]

/-- In a $1$-dimensional integral domain $B$, every maximal ideal $\mathfrak{m}$ satisfies catenary
dimension complementarity $\mathrm{ht}_B(\mathfrak{m}) + \dim(B/\mathfrak{m}) = 1 = \dim B$. -/
theorem Ideal.isCatenaryComplementary_of_isMaximal_of_ringKrullDim_eq_one [IsDomain B]
    {m : Ideal B} [m.IsMaximal] (hB : ringKrullDim B = 1) :
    m.IsCatenaryComplementary :=
  Ideal.isCatenaryComplementary_of_isDomain_of_ringKrullDim_le_one hB.le m

/-- In any nontrivial commutative ring $B$, the improper ideal $\top$ does not satisfy catenary
dimension complementarity because $\dim(B/\top) = -\infty$. -/
theorem Ideal.not_isCatenaryComplementary_top [Nontrivial B] :
    ¬ (⊤ : Ideal B).IsCatenaryComplementary := by
  rw [Ideal.isCatenaryComplementary_iff, Ideal.height_top,
    ringKrullDim_eq_bot_of_subsingleton, WithBot.add_bot]
  exact ne_of_lt (ringKrullDim_nonneg_of_nontrivial.trans_lt' (WithBot.bot_lt_coe 0))

/-- In the product ring $\mathbb{Z} \times \mathbb{Q}$, the product ideal $\top \times \bot$ is
maximal. -/
theorem Ideal.isMaximal_prod_top_bot :
    (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℚ)).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h ↦ one_ne_zero (α := ℚ) h.2, ?_⟩
  rintro J ⟨x, y⟩ hJP hxy hyJ
  have hy_ne : y ≠ 0 := fun h ↦ hxy ⟨trivial, h⟩
  have h1 : (1 : ℤ × ℚ) = (1, 0) + (0, y⁻¹) * (x, y) := by
    ext <;> simp [hy_ne]
  rw [h1]
  exact J.add_mem (hJP ⟨trivial, rfl⟩) (J.mul_mem_left _ hyJ)

/-- In the non-equidimensional product ring $\mathbb{Z} \times \mathbb{Q}$ of Krull dimension at
least $1$, the maximal ideal $\top \times \bot$ has both height $0$ and quotient Krull dimension
$0$, hence fails catenary dimension complementarity. -/
theorem Ideal.not_isCatenaryComplementary_prod_top_bot :
    ¬ (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℚ)).IsCatenaryComplementary := by
  let P : Ideal (ℤ × ℚ) := Ideal.prod ⊤ ⊥
  have hP_max : P.IsMaximal := Ideal.isMaximal_prod_top_bot
  have hP_prime : P.IsPrime := hP_max.isPrime
  have hP_min : P ∈ minimalPrimes (ℤ × ℚ) := by
    refine ⟨⟨hP_prime, bot_le⟩, fun Q ⟨hQ_prime, _⟩ hQP ↦ ?_⟩
    rintro ⟨a, b⟩ ⟨-, rfl : b = 0⟩
    have h10 : ((1 : ℤ), (0 : ℚ)) * (0, 1) ∈ Q := by
      have : ((1 : ℤ), (0 : ℚ)) * (0, 1) = 0 := by ext <;> simp
      rw [this]
      exact Q.zero_mem
    rcases hQ_prime.mem_or_mem h10 with h1 | h2
    · have : ((a : ℤ), (0 : ℚ)) = (a, 0) * (1, 0) := by ext <;> simp
      rw [this]
      exact Q.mul_mem_left _ h1
    · exfalso
      exact one_ne_zero (α := ℚ) (hQP h2).2
  have hht : P.height = 0 := Ideal.height_eq_zero_iff.mpr hP_min
  have hquot : ringKrullDim ((ℤ × ℚ) ⧸ P) = 0 := by
    let : Field ((ℤ × ℚ) ⧸ P) := Ideal.Quotient.field P
    exact (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := (ℤ × ℚ) ⧸ P)).mp inferInstance
  have hdim_ge : (1 : WithBot ℕ∞) ≤ ringKrullDim (ℤ × ℚ) := by
    let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have hp2_lt : (⊥ : Ideal ℤ) < p2 := lt_of_le_of_ne bot_le fun h ↦ by
      have hmem : (2 : ℤ) ∈ p2 := Ideal.mem_span_singleton_self 2
      rw [← h, Ideal.mem_bot] at hmem
      omega
    have hp2_ne_top : p2 ≠ ⊤ := fun h ↦ by
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h ▸ Submodule.mem_top : (1 : ℤ) ∈ p2)
      omega
    have : Nontrivial (ℤ ⧸ p2) := Ideal.Quotient.nontrivial_iff.mpr hp2_ne_top
    have hZ : (1 : WithBot ℕ∞) ≤ ringKrullDim ℤ := by
      calc (1 : WithBot ℕ∞) = 0 + 1 := rfl
        _ ≤ ringKrullDim (ℤ ⧸ p2) + 1 := add_le_add_left ringKrullDim_nonneg_of_nontrivial 1
        _ ≤ ringKrullDim (ℤ ⧸ (⊥ : Ideal ℤ)) :=
          TauCeti.ringKrullDim_quotient_add_one_le_of_lt hp2_lt
        _ = ringKrullDim ℤ := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot ℤ)
    exact hZ.trans (ringKrullDim_le_of_surjective (RingHom.fst ℤ ℚ) Prod.fst_surjective)
  rw [Ideal.isCatenaryComplementary_iff, hht, hquot, WithBot.coe_zero, zero_add]
  exact ne_of_lt (lt_of_lt_of_le (by decide) hdim_ge)

/-- Non-vacuity witness: there exists a nontrivial commutative ring and a prime ideal satisfying
`Ideal.IsCatenaryComplementary`. -/
theorem Ideal.exists_isCatenaryComplementary :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (I : Ideal B) (_ : I.IsPrime),
      I.IsCatenaryComplementary :=
  ⟨ℤ, inferInstance, inferInstance, ⊥, inferInstance, Ideal.isCatenaryComplementary_bot⟩

/-- Non-tautology witness: there exists a nontrivial commutative ring and a prime ideal failing
`Ideal.IsCatenaryComplementary`. -/
theorem Ideal.exists_not_isCatenaryComplementary :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (I : Ideal B) (_ : I.IsPrime),
      ¬ I.IsCatenaryComplementary :=
  ⟨ℤ × ℚ, inferInstance, inferInstance, Ideal.prod ⊤ ⊥, Ideal.isMaximal_prod_top_bot.isPrime,
    Ideal.not_isCatenaryComplementary_prod_top_bot⟩

end CatenaryComplementarityWitnesses
