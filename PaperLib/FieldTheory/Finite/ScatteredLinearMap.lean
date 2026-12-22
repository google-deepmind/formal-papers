/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.LinearSet.MinimumSize

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Scattered Linear Endomorphisms, Gow–Quinlan Kernel Bounds, and Lunardon–Polverino Maps

For a field extension $E / F$, an $F$-linear endomorphism $f : E \to_F E$ is **scattered**
(Blokhuis–Lavrauw 2000; Sheekey 2016) if $f(x) / x = f(y) / y$ ($x, y \in E^\times$) implies
$x / y \in F$, and left or right $K$-partially scattered over an intermediate field $K$
(Longobardi–Zanella 2021) when the implication factors through $K$. Over finite fields, $f$ is
scattered iff every point of the projective linear set $L_{U_f}$ has weight $1$, iff
$|L_{U_f}| = (|E| - 1) / (|F| - 1)$, implying Sheekey's rank bound
$\mathrm{rank}_F(a \cdot \mathrm{id}_E + b \cdot f) \ge [E : F] - 1$ for every nonzero
$(a, b) \in E^2$. This module also establishes the Gow–Quinlan Frobenius kernel dimension bound
and scatteredness of the classical pseudoregulus and Lunardon–Polverino families. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `LinearMap.IsScattered`, `LinearMap.IsLeftPartiallyScattered`,
  `LinearMap.IsRightPartiallyScattered`: scattered and left/right $K$-partially scattered
  $F$-linear endomorphisms of a field extension $E / F$.
* `FiniteField.frobeniusIterLinearMap`: the $k$-th iterated $|F|$-power Frobenius endomorphism
  $x \mapsto x^{|F|^k}$ as an $F$-linear map $E \to_F E$.
* `FiniteField.pseudoregulusLinearMap`, `FiniteField.lunardonPolverinoLinearMap`: the classical
  pseudoregulus ($x \mapsto x^{|F|^s}$) and Lunardon–Polverino
  ($x \mapsto x^{|F|^{[E : F] - (s \bmod [E : F])}} + \delta x^{|F|^s}$) families.

## Main results

* `LinearMap.isScattered_iff_forall_mul`, `LinearMap.isScattered_iff_left_and_right`:
  multiplicative reformulations and intermediate-field decomposition of scatteredness.
* `LinearMap.isScattered_iff_forall_linearSetWeight_eq_one`,
  `LinearMap.isScattered_iff_ncard_linearSet_eq`: Blokhuis–Lavrauw weight-$1$ and
  maximum-cardinality characterizations of scattered endomorphisms.
* `LinearMap.finrank_ker_add_smul_le_one_of_isScattered`,
  `LinearMap.finrank_range_add_smul_ge_of_isScattered`: Sheekey's MRD pencil kernel and rank
  bounds.
* `FiniteField.eq_zero_of_forall_sum_frobeniusIter_eq_zero`,
  `FiniteField.finrank_ker_sum_frobeniusIter_le`: coefficient uniqueness and the Gow–Quinlan
  kernel dimension bound for $\sigma$-linearized operators $\sum_{i=0}^d a_i \sigma_{J i}$.
* `FiniteField.isScattered_pseudoregulusLinearMap`,
  `FiniteField.isScattered_lunardonPolverinoLinearMap`: scatteredness criteria for the
  pseudoregulus and Lunardon–Polverino families, together with concrete `ZMod 3` witnesses.

## References

* A. Blokhuis and M. Lavrauw, "Scattered spaces with respect to a spread in $\mathrm{PG}(n, q)$",
  *Geom. Dedicata* **81** (2000), 231–243.
* G. Lunardon and O. Polverino, "Blocking sets and derivable partial spreads",
  *J. Algebraic Combin.* **14** (2001), 49–56.
* R. Gow and R. Quinlan, "Galois extensions and subspaces of alternating bilinear forms with
  special rank properties", *Linear Algebra Appl.* **430** (2009), 2212–2224, Theorem 5.
* J. Sheekey, "A new family of linear maximum rank distance codes",
  *Adv. Math. Commun.* **10** (2016), no. 3, 475–488.
* G. Longobardi and C. Zanella, "Partially scattered linearized polynomials and rank metric codes",
  *Finite Fields Appl.* **76** (2021), 101914.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York (2002),
  Ch. V–VI, ISBN 978-0-387-95385-4, `doi:10.1007/978-1-4613-0041-0`.
* Valentino Smaldore, Corrado Zanella, Ferdinando Zullo, *New scattered linearized
  quadrinomials*, arXiv:2402.14742 (2026) (source licensed under CC BY 4.0).

## Tags

finite field, scattered linear map, linear set, Frobenius polynomial, Gow–Quinlan bound,
pseudoregulus, Lunardon–Polverino
-/

public section

open scoped LinearAlgebra.Projectivization

/-! ### 1. Scattered and Partially Scattered $F$-Linear Endomorphisms -/

namespace LinearMap

section ScatteredDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma map_div_mul_eq_of_div_eq (f : E →ₗ[F] E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdiv : f x / x = f y / y) : f ((x / y) * y) = (x / y) * f y := by
  rw [div_mul_cancel₀ x hy]
  calc f x = (f x / x) * x := (div_mul_cancel₀ (f x) hx).symm
    _ = (f y / y) * ((x / y) * y) := by rw [hdiv, div_mul_cancel₀ x hy]
    _ = (x / y) * ((f y / y) * y) := by ring
    _ = (x / y) * f y := by rw [div_mul_cancel₀ (f y) hy]

/-- An $F$-linear endomorphism $f : E \to_F E$ of a field extension $E / F$ is **scattered** if
$f(x) / x = f(y) / y$ ($x, y \in E^\times$) implies $x / y \in F$. -/
def IsScattered (f : E →ₗ[F] E) : Prop :=
  ∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → ∃ c : F, algebraMap F E c = x / y

/-- Definitional unfolding of `LinearMap.IsScattered`. -/
theorem isScattered_def (f : E →ₗ[F] E) : f.IsScattered =
    (∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → ∃ c : F, algebraMap F E c = x / y) := by
  rfl

/-- Equivalence characterization of `LinearMap.IsScattered`. -/
@[grind =]
theorem isScattered_iff {f : E →ₗ[F] E} : f.IsScattered ↔
    ∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → ∃ c : F, algebraMap F E c = x / y := by
  rfl

/-- Multiplicative reformulation of `LinearMap.IsScattered`. -/
theorem isScattered_iff_forall_mul {f : E →ₗ[F] E} :
    f.IsScattered ↔ ∀ ⦃ρ x : E⦄, x ≠ 0 → f (ρ * x) = ρ * f x → ∃ c : F, algebraMap F E c = ρ := by
  refine ⟨fun hf ρ x hx hmul ↦ ?_,
    fun h x y hx hy hdiv ↦ h hy (map_div_mul_eq_of_div_eq f hx hy hdiv)⟩
  by_cases hρ : ρ = 0
  · exact ⟨0, by simp [hρ]⟩
  · obtain ⟨c, hc⟩ := hf (mul_ne_zero hρ hx) hx (by rw [hmul, mul_div_mul_left _ _ hρ])
    exact ⟨c, hc.trans (mul_div_cancel_right₀ ρ hx)⟩

/-- Left $K$-partial scatteredness of $f : E \to_F E$ over an intermediate field $K$ of $E / F$:
$f(x) / x = f(y) / y$ ($x, y \ne 0$) implies $x / y \in K$. -/
def IsLeftPartiallyScattered (K : IntermediateField F E) (f : E →ₗ[F] E) : Prop :=
  ∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → x / y ∈ K

/-- Definitional unfolding of `LinearMap.IsLeftPartiallyScattered`. -/
theorem isLeftPartiallyScattered_def (K : IntermediateField F E) (f : E →ₗ[F] E) :
    f.IsLeftPartiallyScattered K =
      (∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → x / y ∈ K) := by
  rfl

/-- Equivalence characterization of `LinearMap.IsLeftPartiallyScattered`. -/
@[grind =]
theorem isLeftPartiallyScattered_iff {K : IntermediateField F E} {f : E →ₗ[F] E} :
    f.IsLeftPartiallyScattered K ↔
      ∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → x / y ∈ K := by
  rfl

/-- Multiplicative reformulation of `LinearMap.IsLeftPartiallyScattered`. -/
theorem isLeftPartiallyScattered_iff_forall_mul {K : IntermediateField F E} {f : E →ₗ[F] E} :
    f.IsLeftPartiallyScattered K ↔ ∀ ⦃ρ x : E⦄, x ≠ 0 → f (ρ * x) = ρ * f x → ρ ∈ K := by
  refine ⟨fun hf ρ x hx hmul ↦ ?_,
    fun h x y hx hy hdiv ↦ h hy (map_div_mul_eq_of_div_eq f hx hy hdiv)⟩
  by_cases hρ : ρ = 0
  · exact hρ ▸ K.zero_mem
  · simpa [mul_div_cancel_right₀ ρ hx] using
      hf (mul_ne_zero hρ hx) hx (by rw [hmul, mul_div_mul_left _ _ hρ])

/-- Right $K$-partial scatteredness of $f : E \to_F E$ over an intermediate field $K$ of $E / F$:
$f(x) / x = f(y) / y$ ($x, y \ne 0$) with $x / y \in K$ implies $x / y \in F$. -/
def IsRightPartiallyScattered (K : IntermediateField F E) (f : E →ₗ[F] E) : Prop :=
  ∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y → x / y ∈ K → ∃ c : F, algebraMap F E c = x / y

/-- Definitional unfolding of `LinearMap.IsRightPartiallyScattered`. -/
theorem isRightPartiallyScattered_def (K : IntermediateField F E) (f : E →ₗ[F] E) :
    f.IsRightPartiallyScattered K = (∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y →
      x / y ∈ K → ∃ c : F, algebraMap F E c = x / y) := by
  rfl

/-- Equivalence characterization of `LinearMap.IsRightPartiallyScattered`. -/
@[grind =]
theorem isRightPartiallyScattered_iff {K : IntermediateField F E} {f : E →ₗ[F] E} :
    f.IsRightPartiallyScattered K ↔ ∀ ⦃x y : E⦄, x ≠ 0 → y ≠ 0 → f x / x = f y / y →
      x / y ∈ K → ∃ c : F, algebraMap F E c = x / y := by
  rfl

/-- Multiplicative reformulation of `LinearMap.IsRightPartiallyScattered`. -/
theorem isRightPartiallyScattered_iff_forall_mul {K : IntermediateField F E} {f : E →ₗ[F] E} :
    f.IsRightPartiallyScattered K ↔ ∀ ⦃ρ : E⦄, ρ ∈ K → ∀ ⦃x : E⦄, x ≠ 0 →
      f (ρ * x) = ρ * f x → ∃ c : F, algebraMap F E c = ρ := by
  refine ⟨fun hf ρ hρK x hx hmul ↦ ?_,
    fun h x y hx hy hdiv hK ↦ h hK hy (map_div_mul_eq_of_div_eq f hx hy hdiv)⟩
  by_cases hρ : ρ = 0
  · exact ⟨0, by simp [hρ]⟩
  · have hK' : (ρ * x) / x ∈ K := by rwa [mul_div_cancel_right₀ ρ hx]
    obtain ⟨c, hc⟩ := hf (mul_ne_zero hρ hx) hx (by rw [hmul, mul_div_mul_left _ _ hρ]) hK'
    exact ⟨c, hc.trans (mul_div_cancel_right₀ ρ hx)⟩

/-- $f : E \to_F E$ is scattered iff it is both left and right $K$-partially scattered. -/
theorem isScattered_iff_left_and_right (K : IntermediateField F E) (f : E →ₗ[F] E) :
    f.IsScattered ↔ f.IsLeftPartiallyScattered K ∧ f.IsRightPartiallyScattered K := by
  refine ⟨fun hf ↦ ⟨fun x y hx hy hdiv ↦ ?_, fun x y hx hy hdiv _ ↦ hf hx hy hdiv⟩,
    fun ⟨hL, hR⟩ x y hx hy hdiv ↦ hR hx hy hdiv (hL hx hy hdiv)⟩
  obtain ⟨c, hc⟩ := hf hx hy hdiv
  exact hc ▸ K.algebraMap_mem c

/-- Every $F$-linear endomorphism is left `⊤`-partially scattered. -/
theorem isLeftPartiallyScattered_top (f : E →ₗ[F] E) : f.IsLeftPartiallyScattered ⊤ :=
  fun _ _ _ _ _ ↦ IntermediateField.mem_top

/-- Every $F$-linear endomorphism is right `⊥`-partially scattered. -/
theorem isRightPartiallyScattered_bot (f : E →ₗ[F] E) : f.IsRightPartiallyScattered ⊥ :=
  fun _ _ _ _ _ h ↦ IntermediateField.mem_bot.mp h

/-- Left `⊥`-partial scatteredness is equivalent to full scatteredness. -/
theorem isLeftPartiallyScattered_bot_iff (f : E →ₗ[F] E) :
    f.IsLeftPartiallyScattered ⊥ ↔ f.IsScattered := by
  simp [isLeftPartiallyScattered_iff, isScattered_iff, IntermediateField.mem_bot]

/-- Right `⊤`-partial scatteredness is equivalent to full scatteredness. -/
theorem isRightPartiallyScattered_top_iff (f : E →ₗ[F] E) :
    f.IsRightPartiallyScattered ⊤ ↔ f.IsScattered := by
  simp [isRightPartiallyScattered_iff, isScattered_iff]

end ScatteredDefs

/-! ### 2. Projective Linear-Set Characterizations and Sheekey's MRD Rank Bound -/

section LinearSetAndRank

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma exists_mk_one_eq_of_mem_linearSet_graph {f : E →ₗ[F] E}
    {P : ℙ E (E × E)} (hP : P ∈ Projectivization.linearSet E (LinearMap.graph f)) :
    ∃ x₀ : E, x₀ ≠ 0 ∧ Projectivization.mk E ((1 : E), f x₀ / x₀) (by simp) = P := by
  obtain ⟨⟨x₀, y₀⟩, hmem, hu0, rfl⟩ := Projectivization.mem_linearSet_iff.mp hP
  have hy₀ : y₀ = f x₀ := (LinearMap.mem_graph_iff f (x₀, y₀)).mp hmem
  subst hy₀
  have hx₀ : x₀ ≠ 0 := fun h ↦ hu0 (Prod.ext h (by simp [h]))
  exact ⟨x₀, hx₀, (Projectivization.mk_eq_mk_iff' E _ _ (by simp) hu0).mpr
    ⟨x₀⁻¹, Prod.ext (inv_mul_cancel₀ hx₀) (by simp [div_eq_mul_inv, mul_comm])⟩⟩

private lemma mem_ker_sub_smul_id_iff (f : E →ₗ[F] E) (d x : E) :
    x ∈ LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E)) ↔ f x = d * x := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, sub_eq_zero]

/-- **Projective weight characterization**: for $[E : F] < \infty$, $f : E \to_F E$ is scattered
iff every point of `Projectivization.linearSet E (LinearMap.graph f)` has weight $1$. -/
theorem isScattered_iff_forall_linearSetWeight_eq_one [FiniteDimensional F E] (f : E →ₗ[F] E) :
    f.IsScattered ↔ ∀ P ∈ Projectivization.linearSet E (LinearMap.graph f),
      Projectivization.linearSetWeight E (LinearMap.graph f) P = 1 := by
  refine ⟨fun hf P hP ↦ ?_, fun hw x y hx hy hdiv ↦ ?_⟩
  · obtain ⟨x₀, hx₀, rfl⟩ := exists_mk_one_eq_of_mem_linearSet_graph hP
    rw [Projectivization.linearSetWeight_graph_mk_one]
    have hker : LinearMap.ker (f - (f x₀ / x₀) • (LinearMap.id : E →ₗ[F] E)) =
        Submodule.span F {x₀} := by
      refine le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · rw [mem_ker_sub_smul_id_iff] at hy
        by_cases hy0 : y = 0
        · exact hy0 ▸ zero_mem _
        · obtain ⟨c, hc⟩ := hf hy0 hx₀ (by rw [hy, mul_div_cancel_right₀ _ hy0])
          exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, hc,
            div_mul_cancel₀ y hx₀]⟩
      · rw [SetLike.mem_coe, mem_ker_sub_smul_id_iff, div_mul_cancel₀ (f x₀) hx₀]
    rw [hker, finrank_span_singleton hx₀]
  · set d := f y / y
    have hP := (Projectivization.mk_one_mem_linearSet_graph_iff f d).mpr ⟨y, hy, rfl⟩
    have hdim : Module.finrank F (LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E))) = 1 := by
      rw [← Projectivization.linearSetWeight_graph_mk_one]
      exact hw _ hP
    have hy_mem := (mem_ker_sub_smul_id_iff f d y).mpr (div_mul_cancel₀ (f y) hy).symm
    have hspan_eq : Submodule.span F {y} = LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E)) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem))
        (by rw [finrank_span_singleton hy, hdim])
    have hx_mem : x ∈ LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E)) := by
      rw [mem_ker_sub_smul_id_iff, ← hdiv, div_mul_cancel₀ (f x) hx]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hx_mem)
    exact ⟨c, eq_div_of_mul_eq hy (by rwa [← Algebra.smul_def])⟩

/-- **Maximum-cardinality characterization** (Blokhuis–Lavrauw 2000): over finite fields $E / F$,
$f : E \to_F E$ is scattered iff $|L_{U_f}| = (|E| - 1) / (|F| - 1)$. -/
theorem isScattered_iff_ncard_linearSet_eq [Finite E] (f : E →ₗ[F] E) :
    f.IsScattered ↔ (Projectivization.linearSet E (LinearMap.graph f)).ncard =
      (Nat.card E - 1) / (Nat.card F - 1) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [isScattered_iff_forall_linearSetWeight_eq_one]
  set S := Projectivization.linearSet E (LinearMap.graph f)
  set w := Projectivization.linearSetWeight E (LinearMap.graph f)
  let _ : Fintype S := Fintype.ofFinite S
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hcardE := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hdvd : Nat.card F - 1 ∣ Nat.card E - 1 := by
    rw [hcardE]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 _
  have hsum : ∑ P ∈ S.toFinset, (Nat.card F ^ w P - 1) = Nat.card E - 1 := by
    rw [Projectivization.sum_pow_linearSetWeight_sub_one (E := E) (LinearMap.graph f),
      Projectivization.finrank_linearMap_graph, ← hcardE]
  have hle : ∀ P ∈ S.toFinset, Nat.card F - 1 ≤ Nat.card F ^ w P - 1 := fun P hP ↦ by
    have hw := (Projectivization.linearSetWeight_pos_iff_mem_linearSet _ P).mpr
      (Set.mem_toFinset.mp hP)
    exact Nat.sub_le_sub_right (by simpa using Nat.pow_le_pow_right (by omega) hw) 1
  rw [Set.ncard_eq_toFinset_card' S]
  refine ⟨fun hall ↦ ?_, fun hcard P hP ↦ ?_⟩
  · have hsum_eq : S.toFinset.card * (Nat.card F - 1) = Nat.card E - 1 := by
      rw [← hsum, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun P hP ↦ by rw [hall P (Set.mem_toFinset.mp hP), pow_one]
    exact Nat.eq_of_mul_eq_mul_right (by omega) (hsum_eq.trans (Nat.div_mul_cancel hdvd).symm)
  · have hsum_eq : ∑ Q ∈ S.toFinset, (Nat.card F - 1) =
        ∑ Q ∈ S.toFinset, (Nat.card F ^ w Q - 1) := by
      rw [Finset.sum_const, smul_eq_mul, hcard, Nat.div_mul_cancel hdvd, hsum]
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq P (Set.mem_toFinset.mpr hP)
    have hpos := Nat.one_le_pow (w P) (Nat.card F) (by omega)
    exact Nat.pow_right_injective hq (show Nat.card F ^ w P = Nat.card F ^ 1 by rw [pow_one]; omega)

/-- **Sheekey's kernel bound**: if $f : E \to_F E$ is scattered, every nonzero pencil map
$a \cdot \mathrm{id}_E + b \cdot f$ has $F$-kernel dimension at most $1$. -/
theorem finrank_ker_add_smul_le_one_of_isScattered {f : E →ₗ[F] E}
    (hf : f.IsScattered) {a b : E} (hab : a ≠ 0 ∨ b ≠ 0) :
    Module.finrank F (LinearMap.ker (a • (LinearMap.id : E →ₗ[F] E) + b • f)) ≤ 1 := by
  set g : E →ₗ[F] E := a • (LinearMap.id : E →ₗ[F] E) + b • f
  by_cases hbot : LinearMap.ker g = ⊥
  · rw [hbot, finrank_bot]
    exact Nat.zero_le 1
  · obtain ⟨x₀, hx₀_mem, hx₀⟩ : ∃ x₀ ∈ LinearMap.ker g, x₀ ≠ 0 := by
      by_contra! h
      exact hbot ((Submodule.eq_bot_iff _).mpr h)
    have hx₀_eq : a * x₀ + b * f x₀ = 0 := by simpa [g, LinearMap.mem_ker] using hx₀_mem
    have hb : b ≠ 0 := fun hb0 ↦ by
      subst hb0
      exact hab.elim
        (fun ha ↦ hx₀ ((mul_eq_zero.mp (by simpa using hx₀_eq)).resolve_left ha)) (fun h ↦ h rfl)
    have hle : LinearMap.ker g ≤ Submodule.span F {x₀} := fun x hx_mem ↦ by
      by_cases hx : x = 0
      · exact hx ▸ zero_mem _
      · have hx_eq : a * x + b * f x = 0 := by simpa [g, LinearMap.mem_ker] using hx_mem
        have hfx : f x / x = -a / b := (div_eq_div_iff hx hb).mpr (by linear_combination hx_eq)
        have hfx₀ : f x₀ / x₀ = -a / b := (div_eq_div_iff hx₀ hb).mpr (by linear_combination hx₀_eq)
        obtain ⟨c, hc⟩ := hf hx hx₀ (hfx.trans hfx₀.symm)
        exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, hc,
          div_mul_cancel₀ x hx₀]⟩
    exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hx₀)

/-- **Sheekey's MRD rank bound**: if $f : E \to_F E$ is scattered and $[E : F] < \infty$, every
nonzero $a \cdot \mathrm{id}_E + b \cdot f$ has $F$-rank at least $[E : F] - 1$. -/
theorem finrank_range_add_smul_ge_of_isScattered [FiniteDimensional F E] {f : E →ₗ[F] E}
    (hf : f.IsScattered) {a b : E} (hab : a ≠ 0 ∨ b ≠ 0) :
    Module.finrank F E - 1 ≤
      Module.finrank F (LinearMap.range (a • (LinearMap.id : E →ₗ[F] E) + b • f)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (a • (LinearMap.id : E →ₗ[F] E) + b • f)
  have hker := finrank_ker_add_smul_le_one_of_isScattered hf hab
  omega

end LinearSetAndRank

end LinearMap

/-! ### 3. Generator-Frobenius Endomorphisms, Coefficient Uniqueness, and Gow–Quinlan Bound -/

namespace FiniteField

section FrobeniusIterAndGowQuinlan

/-- The $k$-th iterated $|F|$-power Frobenius endomorphism $x \mapsto x^{|F|^k}$ of a finite field
extension $E / F$, bundled as an $F$-linear map $E \to_F E$. -/
noncomputable def frobeniusIterLinearMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] (k : ℕ) : E →ₗ[F] E where
  toFun x := x ^ (Nat.card F ^ k)
  map_add' x y := by
    have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    let _ : Fintype F := Fintype.ofFinite F
    simp_rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E k, map_add]
  map_smul' c x := by
    have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    let _ : Fintype F := Fintype.ofFinite F
    simp only [RingHom.id_apply, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E k]
    exact AlgHom.map_smul_of_tower ((FiniteField.frobeniusAlgHom F E) ^ k) c x

/-- Explicit function-level characterization of `FiniteField.frobeniusIterLinearMap`. -/
theorem frobeniusIterLinearMap_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (k : ℕ) : (frobeniusIterLinearMap F E k : E → E) = fun x ↦ x ^ (Nat.card F ^ k) := by rfl

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- Pointwise evaluation of `FiniteField.frobeniusIterLinearMap`. -/
@[simp, grind =]
theorem frobeniusIterLinearMap_apply (k : ℕ) (x : E) :
    frobeniusIterLinearMap F E k x = x ^ (Nat.card F ^ k) := by rfl

/-- At exponent `0`, `frobeniusIterLinearMap` is the identity $F$-linear map. -/
@[simp]
theorem frobeniusIterLinearMap_zero : frobeniusIterLinearMap F E 0 = LinearMap.id := by
  ext x; simp

/-- Addition of exponents in `frobeniusIterLinearMap` corresponds to composition. -/
theorem frobeniusIterLinearMap_add_exp (j k : ℕ) : frobeniusIterLinearMap F E (j + k) =
    (frobeniusIterLinearMap F E j).comp (frobeniusIterLinearMap F E k) := by
  ext x; simp [add_comm j k, pow_add, pow_mul]

private lemma pow_natCard_pow_finrank_mul (m : ℕ) (x : E) :
    x ^ (Nat.card F ^ (Module.finrank F E * m)) = x := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Nat.card F ^ Module.finrank F E = Fintype.card E := by
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card]
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hcard, FiniteField.pow_card]

/-- Reducing the Frobenius iterate exponent modulo $[E : F]$ leaves $x^{|F|^k}$ unchanged on $E$. -/
theorem pow_natCard_pow_mod_finrank (k : ℕ) (x : E) :
    x ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ (k % Module.finrank F E)) := by
  conv_lhs => rw [← Nat.div_add_mod k (Module.finrank F E)]
  rw [pow_add, pow_mul, pow_natCard_pow_finrank_mul]

/-- `frobeniusIterLinearMap F E k` depends on `k` only modulo `Module.finrank F E`. -/
theorem frobeniusIterLinearMap_mod_finrank (k : ℕ) :
    frobeniusIterLinearMap F E k = frobeniusIterLinearMap F E (k % Module.finrank F E) := by
  ext x; exact pow_natCard_pow_mod_finrank k x

private lemma finrank_ker_frobeniusIterLinearMap_sub_id (J : ℕ) :
    Module.finrank F (LinearMap.ker (frobeniusIterLinearMap F E J - LinearMap.id)) =
      Nat.gcd J (Module.finrank F E) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have heq : LinearMap.ker (frobeniusIterLinearMap F E J - LinearMap.id) =
      (IntermediateField.frobeniusPow F E J).toSubalgebra.toSubmodule := by
    ext x; simp [LinearMap.mem_ker, sub_eq_zero, IntermediateField.mem_frobeniusPow]
  rw [heq, ← IntermediateField.finrank_frobeniusPow (K := F) (L := E) J]; rfl

/-- **$\sigma$-linearized coefficient uniqueness**: if $\gcd(J, [E : F]) = 1$ and
$\sum_{i < [E : F]} c_i x^{|F|^{J i}} = 0$ for all $x \in E$, then $c = 0$. -/
theorem eq_zero_of_forall_sum_frobeniusIter_eq_zero {J : ℕ}
    (hJ : Nat.Coprime J (Module.finrank F E)) (c : Fin (Module.finrank F E) → E)
    (h : ∀ x : E,
      ∑ i : Fin (Module.finrank F E), c i * x ^ (Nat.card F ^ (J * (i : ℕ))) = 0) : c = 0 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let n := Module.finrank F E
  have hn : 0 < n := Module.finrank_pos
  -- Step 1: Build the permutation `i ↦ (J * i) % n` on `Fin n` using `gcd(J, n) = 1`.
  let φ : Fin n → Fin n := fun i ↦ ⟨(J * (i : ℕ)) % n, Nat.mod_lt _ hn⟩
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    have hmod : J * (i : ℕ) ≡ J * (j : ℕ) [MOD n] := congrArg Fin.val hij
    have hij' : (i : ℕ) % n = (j : ℕ) % n := hmod.cancel_left_of_coprime hJ.symm
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hij'
    exact Fin.ext hij'
  let e : Fin n ≃ Fin n := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
  have he_val : ∀ i : Fin n, (e i : ℕ) = (J * (i : ℕ)) % n := fun _ ↦ rfl
  -- Step 2: Reindex the sum and apply uniqueness of the standard q-polynomial coefficients.
  let c' : Fin n → E := fun k ↦ c (e.symm k)
  have hc'_eval : ∀ x : E,
      (0 : E →ₗ[F] E) x = ∑ k : Fin n, c' k * x ^ (Nat.card F ^ (k : ℕ)) := fun x ↦ by
    symm
    calc ∑ k : Fin n, c' k * x ^ (Nat.card F ^ (k : ℕ))
        = ∑ i : Fin n, c' (e i) * x ^ (Nat.card F ^ (e i : ℕ)) := (Equiv.sum_comp e _).symm
      _ = ∑ i : Fin n, c i * x ^ (Nat.card F ^ (J * (i : ℕ))) := Finset.sum_congr rfl fun i _ ↦ by
          simp only [c', Equiv.symm_apply_apply, he_val]
          exact congrArg (c i * ·) (pow_natCard_pow_mod_finrank (J * (i : ℕ)) x).symm
      _ = 0 := h x
  obtain ⟨_, _, huniq⟩ := LinearMap.existsUnique_coeff_sum_pow_natCard (0 : E →ₗ[F] E)
  have hc'0 : c' = 0 := (huniq c' hc'_eval).trans (huniq 0 (fun _ ↦ by simp)).symm
  ext i
  simpa [c'] using congrFun hc'0 (e i)

private noncomputable def frobeniusPolyMap (J : ℕ) {m : ℕ} (a : Fin (m + 1) → E) : E →ₗ[F] E :=
  ∑ i : Fin (m + 1), a i • frobeniusIterLinearMap F E (J * (i : ℕ))

private lemma frobeniusPolyMap_apply (J : ℕ) {m : ℕ} (a : Fin (m + 1) → E) (x : E) :
    frobeniusPolyMap (F := F) (E := E) J a x =
      ∑ i : Fin (m + 1), a i * x ^ (Nat.card F ^ (J * (i : ℕ))) := by
  simp [frobeniusPolyMap, LinearMap.sum_apply, smul_eq_mul]

private lemma abel_frobeniusPolyMap_comp_sub {J d : ℕ} (b : Fin (d + 2) → E)
    (hb : ∑ i : Fin (d + 2), b i = 0) :
    let c : Fin (d + 1) → E := fun j ↦ ∑ k : Fin (d + 2), if (j : ℕ) < (k : ℕ) then b k else 0
    (frobeniusPolyMap (F := F) (E := E) J c).comp
        (frobeniusIterLinearMap F E J - LinearMap.id) =
      frobeniusPolyMap (F := F) (E := E) J b := by
  intro c
  let Y : ℕ → (E →ₗ[F] E) := fun m ↦ frobeniusIterLinearMap F E (J * m)
  have hcomp : ∀ j : Fin (d + 1), (Y (j : ℕ)).comp (frobeniusIterLinearMap F E J - LinearMap.id) =
      Y ((j : ℕ) + 1) - Y (j : ℕ) := fun j ↦ by
    ext u
    simp only [Y, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    rw [← LinearMap.comp_apply, ← frobeniusIterLinearMap_add_exp, mul_add, mul_one]
  have hinner : ∀ k : Fin (d + 2),
      (∑ j : Fin (d + 1), if (j : ℕ) < (k : ℕ) then Y ((j : ℕ) + 1) - Y (j : ℕ) else 0) =
        Y (k : ℕ) - Y 0 := fun k ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_range_sub Y (k : ℕ)]
    exact Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩) (fun _ _ ↦ rfl)
  calc (frobeniusPolyMap (F := F) (E := E) J c).comp (frobeniusIterLinearMap F E J - LinearMap.id)
      = ∑ j : Fin (d + 1), c j • (Y ((j : ℕ) + 1) - Y (j : ℕ)) := by
          ext u
          simp only [frobeniusPolyMap, LinearMap.comp_apply, LinearMap.sum_apply,
            LinearMap.smul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← hcomp j, LinearMap.comp_apply]
    _ = ∑ k : Fin (d + 2), b k •
          (∑ j : Fin (d + 1), if (j : ℕ) < (k : ℕ) then Y ((j : ℕ) + 1) - Y (j : ℕ) else 0) := by
          simp_rw [c, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ = ∑ k : Fin (d + 2), b k • Y (k : ℕ) - (∑ k : Fin (d + 2), b k) • Y 0 := by
          simp_rw [hinner, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    _ = frobeniusPolyMap (F := F) (E := E) J b := by rw [hb, zero_smul, sub_zero]; rfl

/-- **Gow–Quinlan Frobenius kernel dimension bound** (Gow & Quinlan 2009, Theorem 5): if
$\gcd(J, [E : F]) = 1$ and $a : \mathrm{Fin}(d + 1) \to E$ is nonzero, then
$\sum_{i = 0}^d a_i \sigma_{J i}$ has $F$-kernel dimension at most $d$. -/
theorem finrank_ker_sum_frobeniusIter_le {J d : ℕ} (hJ : Nat.Coprime J (Module.finrank F E))
    (a : Fin (d + 1) → E) (ha : a ≠ 0) : Module.finrank F (LinearMap.ker
      (∑ i : Fin (d + 1), a i • frobeniusIterLinearMap F E (J * (i : ℕ)))) ≤ d := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  change Module.finrank F (LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J a)) ≤ d
  induction d with
  | zero =>
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
    have hbot : LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J a) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        rw [LinearMap.mem_ker, frobeniusPolyMap_apply, Fin.sum_univ_one] at hx
        exact (mul_eq_zero.mp (by simpa using hx)).resolve_left ha0
    rw [hbot, finrank_bot]
  | succ d ih =>
    by_cases hlast : a (Fin.last (d + 1)) = 0
    · let a' : Fin (d + 1) → E := fun i ↦ a i.castSucc
      have ha' : a' ≠ 0 := fun h0 ↦ ha <| funext fun i ↦ Fin.lastCases hlast (congrFun h0) i
      have heq : frobeniusPolyMap (F := F) (E := E) J a =
          frobeniusPolyMap (F := F) (E := E) J a' := by
        ext x
        rw [frobeniusPolyMap_apply, Fin.sum_univ_castSucc, hlast, zero_mul, add_zero,
          frobeniusPolyMap_apply]
        rfl
      rw [heq]
      exact (ih a' ha').trans (Nat.le_succ d)
    · by_cases hbot : LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J a) = ⊥
      · rw [hbot, finrank_bot]
        exact Nat.zero_le _
      · obtain ⟨x₀, hx₀_mem, hx₀⟩ :
            ∃ x₀ ∈ LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J a), x₀ ≠ 0 := by
          by_contra! h
          exact hbot ((Submodule.eq_bot_iff _).mpr h)
        -- Step 1: Precompose with `u ↦ x₀ * u` to get `Φ_b` with `∑ b_i = 0` and same kernel dim.
        let e₀ : E ≃ₗ[F] E :=
          { toFun := (x₀ * ·), invFun := (x₀⁻¹ * ·), map_add' := mul_add x₀
            map_smul' := fun r u ↦ by simp [Algebra.smul_def, mul_left_comm]
            left_inv := inv_mul_cancel_left₀ hx₀, right_inv := mul_inv_cancel_left₀ hx₀ }
        let b : Fin (d + 2) → E := fun i ↦ a i * x₀ ^ (Nat.card F ^ (J * (i : ℕ)))
        have hcomp_e₀ : frobeniusPolyMap (F := F) (E := E) J b =
            (frobeniusPolyMap (F := F) (E := E) J a).comp e₀.toLinearMap := by
          ext u
          simp [frobeniusPolyMap_apply, e₀, mul_pow, b, mul_assoc]
        have hker_eq : (LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J b)).map
            e₀.toLinearMap = LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J a) := by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, hcomp_e₀, LinearMap.comp_apply]
          exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
            fun hv ↦ ⟨e₀.symm v, by simpa using hv, e₀.apply_symm_apply v⟩⟩
        have hdim_ab : Module.finrank F (LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J a)) =
            Module.finrank F (LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J b)) := by
          rw [← hker_eq]
          exact LinearEquiv.finrank_map_eq e₀ _
        have hb_sum : ∑ i : Fin (d + 2), b i = 0 := by
          have h1 : (frobeniusPolyMap (F := F) (E := E) J b) 1 = 0 := by
            rw [hcomp_e₀, LinearMap.comp_apply]
            simpa [e₀] using LinearMap.mem_ker.mp hx₀_mem
          simpa [frobeniusPolyMap_apply] using h1
        -- Step 2: Form the Abel tail-sum coefficients `c : Fin (d + 1) → E` with `c ≠ 0`.
        let c : Fin (d + 1) → E := fun j ↦ ∑ k : Fin (d + 2), if (j : ℕ) < (k : ℕ) then b k else 0
        have hc_last : c (Fin.last d) = b (Fin.last (d + 1)) := by
          simp only [c, Fin.val_last]
          rw [Finset.sum_eq_single (Fin.last (d + 1))]
          · simp
          · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun _ ↦
              (hk (Fin.ext (by have := k.isLt; simp; omega))).elim
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        have hc_ne : c ≠ 0 := fun hc0 ↦
          mul_ne_zero hlast (pow_ne_zero _ hx₀) (hc_last ▸ congrFun hc0 (Fin.last d))
        -- Step 3: Restrict `T = σ_J - id` to `K = ker Φ_b`; `range(T|_K) ≤ ker Φ_c` and
        -- `dim ker(T|_K) ≤ 1`.
        set K := LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J b)
        set T := frobeniusIterLinearMap F E J - LinearMap.id
        let TK : K →ₗ[F] E := T.comp K.subtype
        have hTK_range : LinearMap.range TK ≤
            LinearMap.ker (frobeniusPolyMap (F := F) (E := E) J c) := by
          rintro _ ⟨u, rfl⟩
          rw [LinearMap.mem_ker]
          change ((frobeniusPolyMap (F := F) (E := E) J c).comp T) (u : E) = 0
          rw [abel_frobeniusPolyMap_comp_sub b hb_sum]
          exact LinearMap.mem_ker.mp u.property
        have hTK_ker : Module.finrank F (LinearMap.ker TK) ≤ 1 := by
          have hmap : (LinearMap.ker TK).map K.subtype ≤ LinearMap.ker T := by
            rintro _ ⟨u, hu, rfl⟩
            exact LinearMap.mem_ker.mp hu
          calc Module.finrank F (LinearMap.ker TK)
              = Module.finrank F ((LinearMap.ker TK).map K.subtype) :=
                (Submodule.equivMapOfInjective K.subtype Subtype.val_injective _).finrank_eq
            _ ≤ Module.finrank F (LinearMap.ker T) := Submodule.finrank_mono hmap
            _ = 1 := by rw [finrank_ker_frobeniusIterLinearMap_sub_id, hJ.gcd_eq_one]
        -- Step 4: Conclude by rank-nullity on `T|_K` and the induction hypothesis on `Φ_c`.
        have hTK_rn := LinearMap.finrank_range_add_finrank_ker TK
        have hTK_rle := (Submodule.finrank_mono hTK_range).trans (ih c hc_ne)
        rw [hdim_ab]
        omega

end FrobeniusIterAndGowQuinlan

/-! ### 4. Pseudoregulus and Lunardon–Polverino Scattered Families -/

section ScatteredFamilies

/-- The **pseudoregulus $F$-linear endomorphism** $x \mapsto x^{|F|^s}$ of $E / F$. -/
noncomputable def pseudoregulusLinearMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] (s : ℕ) : E →ₗ[F] E := frobeniusIterLinearMap F E s

/-- Definitional unfolding of `FiniteField.pseudoregulusLinearMap`. -/
theorem pseudoregulusLinearMap_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (s : ℕ) : pseudoregulusLinearMap F E s = frobeniusIterLinearMap F E s := by rfl

/-- Pointwise evaluation of `FiniteField.pseudoregulusLinearMap`. -/
@[simp, grind =]
theorem pseudoregulusLinearMap_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (s : ℕ) (x : E) :
    pseudoregulusLinearMap F E s x = x ^ (Nat.card F ^ s) := by rfl

/-- Whenever $\gcd(s, [E : F]) = 1$, `FiniteField.pseudoregulusLinearMap F E s` is scattered. -/
theorem isScattered_pseudoregulusLinearMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {s : ℕ} (hs : Nat.Coprime s (Module.finrank F E)) :
    (pseudoregulusLinearMap F E s).IsScattered := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  refine LinearMap.isScattered_iff_forall_mul.mpr fun ρ x hx hmul ↦ ?_
  simp only [pseudoregulusLinearMap_apply, mul_pow] at hmul
  have hmem : ρ ∈ IntermediateField.frobeniusPow F E s :=
    IntermediateField.mem_frobeniusPow.mpr (mul_right_cancel₀ (pow_ne_zero _ hx) hmul)
  rwa [IntermediateField.frobeniusPow_eq_gcd, hs.gcd_eq_one,
    IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem

/-- The **Lunardon–Polverino $F$-linear endomorphism**
$x \mapsto x^{|F|^{[E : F] - (s \bmod [E : F])}} + \delta x^{|F|^s}$ of $E / F$. -/
noncomputable def lunardonPolverinoLinearMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] (s : ℕ) (δ : E) : E →ₗ[F] E :=
  frobeniusIterLinearMap F E (Module.finrank F E - s % Module.finrank F E) +
    δ • frobeniusIterLinearMap F E s

/-- Definitional unfolding of `FiniteField.lunardonPolverinoLinearMap`. -/
theorem lunardonPolverinoLinearMap_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] (s : ℕ) (δ : E) : lunardonPolverinoLinearMap F E s δ =
    frobeniusIterLinearMap F E (Module.finrank F E - s % Module.finrank F E) +
      δ • frobeniusIterLinearMap F E s := by rfl

/-- Pointwise evaluation of `FiniteField.lunardonPolverinoLinearMap`. -/
@[simp, grind =]
theorem lunardonPolverinoLinearMap_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (s : ℕ) (δ x : E) : lunardonPolverinoLinearMap F E s δ x =
    x ^ (Nat.card F ^ (Module.finrank F E - s % Module.finrank F E)) +
      δ * x ^ (Nat.card F ^ s) := by rfl

/-- For $s \le [E : F]$, `lunardonPolverinoLinearMap F E s δ x` equals
$x^{|F|^{[E : F] - s}} + \delta x^{|F|^s}$. -/
theorem lunardonPolverinoLinearMap_apply_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {s : ℕ} (hs : s ≤ Module.finrank F E) (δ x : E) :
    lunardonPolverinoLinearMap F E s δ x =
      x ^ (Nat.card F ^ (Module.finrank F E - s)) + δ * x ^ (Nat.card F ^ s) := by
  rw [lunardonPolverinoLinearMap_apply]
  rcases hs.lt_or_eq with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [Nat.mod_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      ← mul_one (Module.finrank F E), pow_natCard_pow_finrank_mul 1 x]

private lemma norm_pow_natCard_pow {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (k : ℕ) (z : E) : Algebra.norm F (z ^ (Nat.card F ^ k)) = Algebra.norm F z := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hbase : ∀ c : F, c ^ (Nat.card F ^ k) = c := fun c ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]
  apply (algebraMap F E).injective
  rw [FiniteField.algebraMap_norm_eq_pow, ← pow_mul, mul_comm (Nat.card F ^ k), pow_mul,
    ← FiniteField.algebraMap_norm_eq_pow, ← map_pow, hbase]

/-- **Lunardon–Polverino scatteredness theorem** (Lunardon & Polverino 2001; Sheekey 2016): if
$\gcd(s, [E : F]) = 1$, $\delta \ne 0$, and $\mathrm{N}_{E / F}(\delta) \ne 1$, then
`FiniteField.lunardonPolverinoLinearMap F E s δ` is scattered. -/
theorem isScattered_lunardonPolverinoLinearMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {s : ℕ} (hs : Nat.Coprime s (Module.finrank F E)) {δ : E} (hδ0 : δ ≠ 0)
    (hδ1 : Algebra.norm F δ ≠ 1) : (lunardonPolverinoLinearMap F E s δ).IsScattered := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set n := Module.finrank F E
  have hn : 0 < n := Module.finrank_pos
  set r := n - s % n
  refine LinearMap.isScattered_iff_forall_mul.mpr fun ρ x hx hmul ↦ ?_
  -- Step 1: Expand `ℓ_{s,δ}(ρ * x) = ρ * ℓ_{s,δ}(x)` and handle the fixed-field case `ρ^(q^r) = ρ`.
  simp only [lunardonPolverinoLinearMap_apply, mul_pow] at hmul
  have hrel : (ρ ^ (Nat.card F ^ r) - ρ) * x ^ (Nat.card F ^ r) +
      δ * (ρ ^ (Nat.card F ^ s) - ρ) * x ^ (Nat.card F ^ s) = 0 := by linear_combination hmul
  by_cases hρr : ρ ^ (Nat.card F ^ r) = ρ
  · rw [hρr, sub_self, zero_mul, zero_add, mul_eq_zero, mul_eq_zero] at hrel
    have hmem : ρ ∈ IntermediateField.frobeniusPow F E s := IntermediateField.mem_frobeniusPow.mpr
      (sub_eq_zero.mp ((hrel.resolve_right (pow_ne_zero _ hx)).resolve_left hδ0))
    rwa [IntermediateField.frobeniusPow_eq_gcd, hs.gcd_eq_one,
      IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
  · -- Step 2: Otherwise relate `u = ρ^(q^s) - ρ` to `u^(q^r)` and cancel relative norms.
    exfalso
    set u := ρ ^ (Nat.card F ^ s) - ρ
    have hsr_mod : (s + r) % n = 0 := by
      have hlt := Nat.mod_lt s hn
      have hdiv := Nat.div_add_mod s n
      rw [show s + r = n * (s / n + 1) by rw [mul_add, mul_one]; dsimp only [r]; omega,
        Nat.mul_mod_right]
    have hu_pow : u ^ (Nat.card F ^ r) = -(ρ ^ (Nat.card F ^ r) - ρ) := by
      have hsub := map_sub (frobeniusIterLinearMap F E r) (ρ ^ (Nat.card F ^ s)) ρ
      dsimp only [u]
      change (ρ ^ (Nat.card F ^ s) - ρ) ^ (Nat.card F ^ r) = _ at hsub
      rw [hsub, frobeniusIterLinearMap_apply, frobeniusIterLinearMap_apply, ← pow_mul,
        ← pow_add, pow_natCard_pow_mod_finrank (s + r) ρ, hsr_mod, pow_zero, pow_one]
      ring
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, zero_pow (pow_ne_zero _ (Nat.card_pos.ne'))] at hu_pow
      exact hρr (sub_eq_zero.mp (neg_eq_zero.mp hu_pow.symm))
    have hprod : δ * u * x ^ (Nat.card F ^ s) = u ^ (Nat.card F ^ r) * x ^ (Nat.card F ^ r) := by
      rw [hu_pow]; linear_combination hrel
    have hnorm := congrArg (Algebra.norm F) hprod
    rw [map_mul, map_mul, map_mul, norm_pow_natCard_pow, norm_pow_natCard_pow,
      norm_pow_natCard_pow] at hnorm
    have hnx : Algebra.norm F x ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hx
    have hnu : Algebra.norm F u ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hu_ne
    exact hδ1 (mul_right_cancel₀ hnu ((mul_right_cancel₀ hnx hnorm).trans (one_mul _).symm))

end ScatteredFamilies

/-! ### 5. Concrete Positive and Negative Non-Vacuity Witnesses Over `ZMod 3` -/

section Witnesses

/-- Positive witness on `GaloisField 3 2` over `ZMod 3`: $x \mapsto x^3$ is scattered. -/
theorem isScattered_pseudoregulusLinearMap_galoisField_three_two :
    (pseudoregulusLinearMap (ZMod 3) (GaloisField 3 2) 1).IsScattered :=
  isScattered_pseudoregulusLinearMap (Nat.coprime_one_left _)

/-- Negative witness on `GaloisField 3 2` over `ZMod 3`: `LinearMap.id` is not scattered. -/
theorem not_isScattered_id_galoisField_three_two :
    ¬ (LinearMap.id : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2).IsScattered := fun h ↦ by
  have hsurj : Function.Surjective (algebraMap (ZMod 3) (GaloisField 3 2)) := fun ρ ↦
    LinearMap.isScattered_iff_forall_mul.mp h one_ne_zero (by simp)
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [GaloisField.card 3 2 (by decide), Nat.card_zmod] at hle
  omega

/-- Witness on `GaloisField 3 3` over `ZMod 3`: $x \mapsto x^9 - x^3$ is scattered. -/
theorem isScattered_lunardonPolverinoLinearMap_galoisField_three_three :
    (lunardonPolverinoLinearMap (ZMod 3) (GaloisField 3 3) 1 (-1)).IsScattered := by
  refine isScattered_lunardonPolverinoLinearMap (Nat.coprime_one_left _)
    (neg_ne_zero.mpr one_ne_zero) fun hnorm ↦ ?_
  have hmap := congrArg (algebraMap (ZMod 3) (GaloisField 3 3)) hnorm
  rw [FiniteField.algebraMap_norm_eq_pow, GaloisField.card 3 3 (by decide), Nat.card_zmod,
    show (3 ^ 3 - 1) / (3 - 1) = 13 by decide, Odd.neg_one_pow ⟨6, by omega⟩,
    show (-1 : GaloisField 3 3) = algebraMap (ZMod 3) (GaloisField 3 3) (-1) by
      rw [map_neg, map_one]] at hmap
  exact absurd ((algebraMap (ZMod 3) (GaloisField 3 3)).injective hmap) (by decide)

end Witnesses

end FiniteField
