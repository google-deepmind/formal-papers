module

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.FieldTheory.Finite.ScatteredLinearMap
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# $(2, 3)$-Evasive Eight-Dimensional Subspaces in Degree Four

Let $E / F$ be a finite field extension of degree $[E : F] = 4$ with base field cardinality
$q = |F|$ and characteristic $2$. For any $b \in E$, this module constructs the explicit
$8$-dimensional $F$-subspace
$$U_b = \{(x, y, x^q + y^{q^3}, y^q + b x^{q^3}) : x, y \in E\} \le E^4$$
and proves that $U_b$ is $(2, 3)$-evasive over $E$ whenever $b^{q^2} \neq b$ and
(for $q > 2$) $N_{E/F}(b) \neq 1$. Since such a parameter $b \in E$ always exists, this
establishes the existence of an $8$-dimensional $(2, 3)$-evasive $F$-subspace of $E^4$
for every degree-$4$ extension of finite fields in characteristic $2$.

## Main definitions

* `PaperLib.Projectivization.evasiveFourSpaceSubmodule`: the $F$-subspace $U_b \le E^4$
  defined as the image of $(x, y) \mapsto (x, y, x^q + y^{q^3}, y^q + b x^{q^3})$.

## Main results

* `PaperLib.Projectivization.mem_evasiveFourSpaceSubmodule_iff`: membership
  characterization for `evasiveFourSpaceSubmodule`.
* `PaperLib.Projectivization.finrank_evasiveFourSpaceSubmodule`: $\dim_F U_b = 8$ when
  $[E : F] = 4$.
* `PaperLib.Projectivization.span_evasiveFourSpaceSubmodule_eq_top`: $\mathrm{span}_E(U_b) = E^4$
  when $[E : F] = 4$ and $b \neq 0$.
* `PaperLib.Projectivization.isEvasive_two_three_evasiveFourSpaceSubmodule`:
  $(2, 3)$-evasiveness of $U_b$ in characteristic $2$ under $b^{q^2} \neq b$ and
  $(2 < |F| \to N_{E/F}(b) \neq 1)$.
* `PaperLib.Projectivization.exists_isEvasive_two_three_finrank_eight_of_char_two`:
  existence of an $8$-dimensional $(2, 3)$-evasive $F$-subspace of $E^4$ for every
  degree-$4$ finite field extension $E / F$ of characteristic $2$.

## References

* D. Bartoli, G. Marino, and A. Neri, *New MRD codes from linear cutting blocking sets*,
  Ann. Mat. Pura Appl. (4) **202** (2023), no. 1, 115–142,
  DOI: 10.1007/s10231-022-01234-6, Proposition 4.9.
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Projectivization

/-! ### Private Frobenius, Linearized-Polynomial, and Characteristic-2 Helpers -/

section CharTwoHelpers

private lemma charTwo_add_eq_zero_iff {E : Type*} [Field E] (hchar : CharP E 2) (x y : E) :
    x + y = 0 ↔ x = y := by
  have _ : CharP E 2 := hchar
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

private lemma finite_base (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] :
    Finite F :=
  Finite.of_injective _ (algebraMap F E).injective

end CharTwoHelpers

section Helpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma pow_q_mod_four (hm : Module.finrank F E = 4) (k : ℕ) (x : E) :
    x ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ (k % 4)) := by
  simpa [hm] using FiniteField.pow_natCard_pow_mod_finrank (F := F) k x

private lemma pow_q_pow (hm : Module.finrank F E = 4) (a b : ℕ) (x : E) :
    (x ^ (Nat.card F ^ a)) ^ (Nat.card F ^ b) = x ^ (Nat.card F ^ ((a + b) % 4)) := by
  rw [← pow_mul, ← pow_add, pow_q_mod_four (F := F) hm]

omit [Field F] [Algebra F E] [Finite E] in
private lemma pow_q1_q1 (x : E) : (x ^ Nat.card F) ^ Nat.card F = x ^ (Nat.card F ^ 2) := by
  rw [← pow_mul, ← sq]

private lemma pow_q1_q2 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ Nat.card F) ^ (Nat.card F ^ 2) = x ^ (Nat.card F ^ 3) := by
  simpa using pow_q_pow (F := F) hm 1 2 x

private lemma pow_q1_q3 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ Nat.card F) ^ (Nat.card F ^ 3) = x := by
  simpa using pow_q_pow (F := F) hm 1 3 x

private lemma pow_q2_q1 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ (Nat.card F ^ 2)) ^ Nat.card F = x ^ (Nat.card F ^ 3) := by
  simpa using pow_q_pow (F := F) hm 2 1 x

private lemma pow_q2_q2 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ (Nat.card F ^ 2)) ^ (Nat.card F ^ 2) = x := by
  simpa using pow_q_pow (F := F) hm 2 2 x

private lemma pow_q2_q3 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ (Nat.card F ^ 2)) ^ (Nat.card F ^ 3) = x ^ Nat.card F := by
  simpa using pow_q_pow (F := F) hm 2 3 x

private lemma pow_q3_q1 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ (Nat.card F ^ 3)) ^ Nat.card F = x := by
  simpa using pow_q_pow (F := F) hm 3 1 x

private lemma pow_q3_q2 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ (Nat.card F ^ 3)) ^ (Nat.card F ^ 2) = x ^ Nat.card F := by
  simpa using pow_q_pow (F := F) hm 3 2 x

private lemma pow_q3_q3 (hm : Module.finrank F E = 4) (x : E) :
    (x ^ (Nat.card F ^ 3)) ^ (Nat.card F ^ 3) = x ^ (Nat.card F ^ 2) := by
  simpa using pow_q_pow (F := F) hm 3 3 x

private lemma add_pow_q (k : ℕ) (x y : E) :
    (x + y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) + y ^ (Nat.card F ^ k) := by
  have h := (FiniteField.frobeniusIterLinearMap F E k).map_add x y
  simpa only [FiniteField.frobeniusIterLinearMap_apply] using h

private lemma add_pow_q1 (x y : E) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  simpa only [pow_one] using add_pow_q (F := F) 1 x y

private lemma algebraMap_norm_eq_mul_four (hm : Module.finrank F E = 4) (x : E) :
    algebraMap F E (Algebra.norm F x) =
      x * x ^ Nat.card F * x ^ (Nat.card F ^ 2) * x ^ (Nat.card F ^ 3) := by
  have _ : Finite F := finite_base F E
  rw [FiniteField.algebraMap_norm_eq_pow_sum, hm]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, pow_add]

private lemma norm_div_pow_q_eq_one (hm : Module.finrank F E = 4) {z : E} (hz : z ≠ 0) :
    Algebra.norm F (z / z ^ Nat.card F) = 1 := by
  apply (algebraMap F E).injective
  rw [map_one, algebraMap_norm_eq_mul_four (F := F) hm]
  have hq1 : z ^ Nat.card F ≠ 0 := pow_ne_zero _ hz
  have hq2 : z ^ (Nat.card F ^ 2) ≠ 0 := pow_ne_zero _ hz
  have hq3 : z ^ (Nat.card F ^ 3) ≠ 0 := pow_ne_zero _ hz
  rw [div_pow, div_pow, div_pow, pow_q1_q1, pow_q1_q2 hm, pow_q1_q3 hm]
  field_simp

private lemma eq_zero_of_forall_four_frobenius (hm : Module.finrank F E = 4)
    (c0 c1 c2 c3 : E)
    (h : ∀ x : E, c0 * x + c1 * x ^ Nat.card F +
      c2 * x ^ (Nat.card F ^ 2) + c3 * x ^ (Nat.card F ^ 3) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  let c : Fin (Module.finrank F E) → E := fun i ↦
    match (i : ℕ) with
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | _ => c3
  have hc : c = 0 := by
    apply FiniteField.eq_zero_of_forall_sum_frobeniusIter_eq_zero (J := 1) (Nat.coprime_one_left _)
    intro x
    have hsum : ∑ i : Fin (Module.finrank F E), c i * x ^ (Nat.card F ^ (1 * (i : ℕ))) =
        ∑ i : Fin 4, c (Fin.cast hm.symm i) * x ^ (Nat.card F ^ (i : ℕ)) := by
      rw [← Equiv.sum_comp (finCongr hm.symm)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [finCongr_apply]
    rw [hsum, Fin.sum_univ_four]
    simpa [c, pow_zero, pow_one] using h x
  exact ⟨by simpa [c] using congr_fun hc ⟨0, by omega⟩,
    by simpa [c] using congr_fun hc ⟨1, by omega⟩,
    by simpa [c] using congr_fun hc ⟨2, by omega⟩,
    by simpa [c] using congr_fun hc ⟨3, by omega⟩⟩

private lemma finrank_le_of_vanish_frobenius_two
    {S : Submodule F E} {a0 a1 : E} (ha : a0 ≠ 0 ∨ a1 ≠ 0)
    (hS : ∀ x ∈ S, a0 * x + a1 * x ^ Nat.card F = 0) :
    Module.finrank F S ≤ 1 := by
  let a : Fin 2 → E := ![a0, a1]
  have ha_ne : a ≠ 0 := by
    intro h0
    rcases ha with h | h
    · exact h (by simpa [a] using congr_fun h0 0)
    · exact h (by simpa [a] using congr_fun h0 1)
  let L : E →ₗ[F] E := ∑ i : Fin 2, a i • FiniteField.frobeniusIterLinearMap F E (1 * (i : ℕ))
  have hle : S ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker]
    simpa [L, a, Fin.sum_univ_two, FiniteField.frobeniusIterLinearMap_apply] using hS x hx
  have hker := FiniteField.finrank_ker_sum_frobeniusIter_le (F := F) (E := E) (J := 1) (d := 1)
    (Nat.coprime_one_left _) a ha_ne
  exact (Submodule.finrank_mono hle).trans hker

private lemma finrank_le_of_vanish_frobenius_three
    {S : Submodule F E} {a0 a1 a2 : E} (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0)
    (hS : ∀ x ∈ S, a0 * x + a1 * x ^ Nat.card F + a2 * x ^ (Nat.card F ^ 2) = 0) :
    Module.finrank F S ≤ 2 := by
  let a : Fin 3 → E := ![a0, a1, a2]
  have ha_ne : a ≠ 0 := by
    intro h0
    rcases ha with h | h | h
    · exact h (by simpa [a] using congr_fun h0 0)
    · exact h (by simpa [a] using congr_fun h0 1)
    · exact h (by simpa [a] using congr_fun h0 2)
  let L : E →ₗ[F] E := ∑ i : Fin 3, a i • FiniteField.frobeniusIterLinearMap F E (1 * (i : ℕ))
  have hle : S ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker]
    simpa [L, a, Fin.sum_univ_three, FiniteField.frobeniusIterLinearMap_apply] using hS x hx
  have hker := FiniteField.finrank_ker_sum_frobeniusIter_le (F := F) (E := E) (J := 1) (d := 2)
    (Nat.coprime_one_left _) a ha_ne
  exact (Submodule.finrank_mono hle).trans hker

private lemma finrank_le_of_vanish_frobenius_four
    {S : Submodule F E} {a0 a1 a2 a3 : E} (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0)
    (hS : ∀ x ∈ S, a0 * x + a1 * x ^ Nat.card F +
      a2 * x ^ (Nat.card F ^ 2) + a3 * x ^ (Nat.card F ^ 3) = 0) :
    Module.finrank F S ≤ 3 := by
  let a : Fin 4 → E := ![a0, a1, a2, a3]
  have ha_ne : a ≠ 0 := by
    intro h0
    rcases ha with h | h | h | h
    · exact h (by simpa [a] using congr_fun h0 0)
    · exact h (by simpa [a] using congr_fun h0 1)
    · exact h (by simpa [a] using congr_fun h0 2)
    · exact h (by simpa [a] using congr_fun h0 3)
  let L : E →ₗ[F] E := ∑ i : Fin 4, a i • FiniteField.frobeniusIterLinearMap F E (1 * (i : ℕ))
  have hle : S ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker]
    simpa [L, a, Fin.sum_univ_four, FiniteField.frobeniusIterLinearMap_apply] using hS x hx
  have hker := FiniteField.finrank_ker_sum_frobeniusIter_le (F := F) (E := E) (J := 1) (d := 3)
    (Nat.coprime_one_left _) a ha_ne
  exact (Submodule.finrank_mono hle).trans hker

private lemma coeffs_eq_zero_of_vanish_frobenius_three
    {S : Submodule F E} (hSdim : Module.finrank F S = 3) {a0 a1 a2 : E}
    (hS : ∀ x ∈ S, a0 * x + a1 * x ^ Nat.card F + a2 * x ^ (Nat.card F ^ 2) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  by_contra h
  have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by tauto
  have hle := finrank_le_of_vanish_frobenius_three hne hS
  omega

end Helpers

/-! ### Explicit Four-Space Submodule, Dimension, and Spanning -/

private noncomputable def evasiveFourSpaceMap (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (b : E) : (E × E) →ₗ[F] (Fin 4 → E) :=
  LinearMap.pi ![
    LinearMap.fst F E E,
    LinearMap.snd F E E,
    (FiniteField.frobeniusIterLinearMap F E 1).comp (LinearMap.fst F E E) +
      (FiniteField.frobeniusIterLinearMap F E 3).comp (LinearMap.snd F E E),
    (FiniteField.frobeniusIterLinearMap F E 1).comp (LinearMap.snd F E E) +
      (b • FiniteField.frobeniusIterLinearMap F E 3).comp (LinearMap.fst F E E)
  ]

private lemma evasiveFourSpaceMap_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (b : E) (p : E × E) :
    evasiveFourSpaceMap F E b p =
      ![p.1, p.2,
        p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3),
        p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3)] := by
  ext i
  fin_cases i <;>
    simp [evasiveFourSpaceMap, FiniteField.frobeniusIterLinearMap_apply]

private lemma evasiveFourSpaceMap_injective {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (b : E) :
    Function.Injective (evasiveFourSpaceMap F E b) := by
  intro p₁ p₂ h
  have h0 : (evasiveFourSpaceMap F E b p₁) 0 = (evasiveFourSpaceMap F E b p₂) 0 :=
    congr_fun h 0
  have h1 : (evasiveFourSpaceMap F E b p₁) 1 = (evasiveFourSpaceMap F E b p₂) 1 :=
    congr_fun h 1
  rw [evasiveFourSpaceMap_apply, evasiveFourSpaceMap_apply] at h0 h1
  exact Prod.ext h0 h1

/-- The explicit $F$-subspace
$$U_b = \{(x, y, x^q + y^{q^3}, y^q + b x^{q^3}) : x, y \in E\} \le E^4$$
where $q = |F|$, defined as the range of the corresponding $F$-linear map from $E \times E$. -/
noncomputable def evasiveFourSpaceSubmodule (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (b : E) : Submodule F (Fin 4 → E) :=
  LinearMap.range (evasiveFourSpaceMap F E b)

/-- A vector in $E^4$ belongs to `evasiveFourSpaceSubmodule F E b` if and only if it is of the form
`(x, y, x ^ q + y ^ q ^ 3, y ^ q + b * x ^ q ^ 3)` for some `x, y : E`. -/
theorem mem_evasiveFourSpaceSubmodule_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {b : E} {v : Fin 4 → E} :
    v ∈ evasiveFourSpaceSubmodule F E b ↔
      ∃ x y : E, v = ![x, y,
        x ^ Nat.card F + y ^ (Nat.card F ^ 3),
        y ^ Nat.card F + b * x ^ (Nat.card F ^ 3)] := by
  simp only [evasiveFourSpaceSubmodule, LinearMap.mem_range, Prod.exists,
    evasiveFourSpaceMap_apply, eq_comm]

/-- For a degree-$4$ finite field extension $E / F$ and any $b \in E$, the $F$-subspace
`evasiveFourSpaceSubmodule F E b` has $F$-dimension $8$. -/
theorem finrank_evasiveFourSpaceSubmodule {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : Module.finrank F E = 4) (b : E) :
    Module.finrank F (evasiveFourSpaceSubmodule F E b) = 8 := by
  have _ : Finite F := finite_base F E
  rw [evasiveFourSpaceSubmodule, LinearMap.finrank_range_of_inj (evasiveFourSpaceMap_injective b),
    Module.finrank_prod, hm]

/-- For a degree-$4$ finite field extension $E / F$ and any nonzero $b \in E$, the $E$-linear span
of `evasiveFourSpaceSubmodule F E b` is all of $E^4$. -/
theorem span_evasiveFourSpaceSubmodule_eq_top {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : Module.finrank F E = 4) {b : E} (hb : b ≠ 0) :
    Submodule.span E (evasiveFourSpaceSubmodule F E b : Set (Fin 4 → E)) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span E (evasiveFourSpaceSubmodule F E b : Set (Fin 4 → E)) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let a : Fin 4 → E := fun i ↦ f (Pi.single i 1)
  have hf_eval : ∀ u : Fin 4 → E,
      f u = a 0 * u 0 + a 1 * u 1 + a 2 * u 2 + a 3 * u 3 := by
    intro u
    have hu : u = ∑ i : Fin 4, u i • Pi.single i (1 : E) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_four, a, mul_comm]
  have hxy : ∀ x y : E,
      a 0 * x + a 1 * y + a 2 * (x ^ Nat.card F + y ^ (Nat.card F ^ 3)) +
        a 3 * (y ^ Nat.card F + b * x ^ (Nat.card F ^ 3)) = 0 := by
    intro x y
    have hmem : evasiveFourSpaceMap F E b (x, y) ∈
        Submodule.span E (evasiveFourSpaceSubmodule F E b : Set (Fin 4 → E)) :=
      Submodule.subset_span ⟨(x, y), rfl⟩
    have h0 : f (evasiveFourSpaceMap F E b (x, y)) = 0 := hker hmem
    rw [hf_eval, evasiveFourSpaceMap_apply] at h0
    simpa using h0
  have hx : ∀ x : E,
      a 0 * x + a 2 * x ^ Nat.card F + 0 * x ^ (Nat.card F ^ 2) +
        (a 3 * b) * x ^ (Nat.card F ^ 3) = 0 := by
    intro x
    have _ : Finite F := finite_base F E
    have hq0 : Nat.card F ≠ 0 := Nat.card_pos.ne'
    have hq3 : Nat.card F ^ 3 ≠ 0 := pow_ne_zero 3 hq0
    have h0 := hxy x 0
    simp only [mul_zero, zero_pow hq0, zero_pow hq3, add_zero, zero_add] at h0
    linear_combination h0
  obtain ⟨ha0, ha2, _, ha3b⟩ := eq_zero_of_forall_four_frobenius hm (a 0) (a 2) 0 (a 3 * b) hx
  have ha3 : a 3 = 0 := (mul_eq_zero.mp ha3b).resolve_right hb
  have ha1 : a 1 = 0 := by
    have h1 := hxy 0 1
    rw [ha0, ha2, ha3] at h1
    simpa using h1
  apply hf0
  apply LinearMap.ext
  intro u
  rw [hf_eval, ha0, ha1, ha2, ha3]
  simp

/-! ### Private Case-Splitting Proofs for $(2, 3)$-Evasiveness -/

section EvasiveProof

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma finrank_le_three_caseB1 (hm : Module.finrank F E = 4)
    {K : Submodule F (E × E)} {r1 r2 r3 : E} (hr : r2 ≠ 0 ∨ r3 ≠ 0)
    (hK1 : ∀ p ∈ K, p.1 = 0)
    (hK2 : ∀ p ∈ K, r1 * p.2 + r2 * p.2 ^ (Nat.card F ^ 3) + r3 * p.2 ^ Nat.card F = 0) :
    Module.finrank F K ≤ 3 := by
  let p2 : K →ₗ[F] E := (LinearMap.snd F E E).comp K.subtype
  have hp2_inj : Function.Injective p2 := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ h
    apply Subtype.ext
    exact Prod.ext ((hK1 u hu).trans (hK1 v hv).symm) h
  rw [(LinearMap.finrank_range_of_inj hp2_inj).symm]
  have hvan : ∀ y ∈ LinearMap.range p2,
      r2 ^ Nat.card F * y + r1 ^ Nat.card F * y ^ Nat.card F +
        r3 ^ Nat.card F * y ^ (Nat.card F ^ 2) = 0 := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    change r2 ^ Nat.card F * u.2 + r1 ^ Nat.card F * u.2 ^ Nat.card F +
      r3 ^ Nat.card F * u.2 ^ (Nat.card F ^ 2) = 0
    have h0 := congr_arg (fun z : E ↦ z ^ Nat.card F) (hK2 u hu)
    have _ : Finite F := finite_base F E
    rw [zero_pow Nat.card_pos.ne', add_pow_q1, add_pow_q1, mul_pow, mul_pow, mul_pow,
      pow_q3_q1 hm, pow_q1_q1] at h0
    linear_combination h0
  have hne : r2 ^ Nat.card F ≠ 0 ∨ r1 ^ Nat.card F ≠ 0 ∨ r3 ^ Nat.card F ≠ 0 :=
    hr.elim (fun h ↦ Or.inl (pow_ne_zero _ h)) (fun h ↦ Or.inr (Or.inr (pow_ne_zero _ h)))
  exact (finrank_le_of_vanish_frobenius_three hne hvan).trans (by decide)

private lemma finrank_le_three_caseB2 (hm : Module.finrank F E = 4) (hchar : CharP E 2)
    {b a r0 r2 r3 : E} (hb_quad : b ^ (Nat.card F ^ 2) ≠ b) (hr : r2 ≠ 0 ∨ r3 ≠ 0)
    {K : Submodule F (E × E)}
    (hK1 : ∀ p ∈ K, p.2 = a * p.1)
    (hK2 : ∀ p ∈ K,
      r0 * p.1 + r2 * (p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3)) +
        r3 * (p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3)) = 0) :
    Module.finrank F K ≤ 3 := by
  let p1 : K →ₗ[F] E := (LinearMap.fst F E E).comp K.subtype
  have hp1_inj : Function.Injective p1 := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ h
    change u.1 = v.1 at h
    apply Subtype.ext
    refine Prod.ext h ?_
    rw [hK1 u hu, hK1 v hv, h]
  rw [(LinearMap.finrank_range_of_inj hp1_inj).symm]
  set c0 := r2 * a ^ (Nat.card F ^ 3) + r3 * b
  set c2 := r2 + r3 * a ^ Nat.card F
  have hvan : ∀ x ∈ LinearMap.range p1,
      c0 ^ Nat.card F * x + r0 ^ Nat.card F * x ^ Nat.card F +
        c2 ^ Nat.card F * x ^ (Nat.card F ^ 2) = 0 := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    change c0 ^ Nat.card F * u.1 + r0 ^ Nat.card F * u.1 ^ Nat.card F +
      c2 ^ Nat.card F * u.1 ^ (Nat.card F ^ 2) = 0
    have h0 := hK2 u hu
    rw [hK1 u hu, mul_pow, mul_pow] at h0
    have h0' : r0 * u.1 + c2 * u.1 ^ Nat.card F + c0 * u.1 ^ (Nat.card F ^ 3) = 0 := by
      simp only [c0, c2]
      linear_combination h0
    have hpow := congr_arg (fun z : E ↦ z ^ Nat.card F) h0'
    have _ : Finite F := finite_base F E
    rw [zero_pow Nat.card_pos.ne', add_pow_q1, add_pow_q1, mul_pow, mul_pow, mul_pow,
      pow_q3_q1 hm, pow_q1_q1] at hpow
    linear_combination hpow
  have hne : c0 ^ Nat.card F ≠ 0 ∨ r0 ^ Nat.card F ≠ 0 ∨ c2 ^ Nat.card F ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨hc0p, _, hc2p⟩ := hall
    have hc0 : c0 = 0 := eq_zero_of_pow_eq_zero hc0p
    have hc2 : c2 = 0 := eq_zero_of_pow_eq_zero hc2p
    have hr2 : r2 = r3 * a ^ Nat.card F := (charTwo_add_eq_zero_iff hchar _ _).mp hc2
    have hr3_ne : r3 ≠ 0 := by
      intro hr3
      rcases hr with h | h
      · exact h (by rw [hr2, hr3, zero_mul])
      · exact h hr3
    have hprod : r3 * (a ^ Nat.card F * a ^ (Nat.card F ^ 3) + b) = 0 := by
      have hc0' : r2 * a ^ (Nat.card F ^ 3) + r3 * b = 0 := hc0
      rw [hr2] at hc0'
      linear_combination hc0'
    have hsum : a ^ Nat.card F * a ^ (Nat.card F ^ 3) + b = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hr3_ne
    have hb_eq : b = a ^ Nat.card F * a ^ (Nat.card F ^ 3) :=
      ((charTwo_add_eq_zero_iff hchar _ _).mp hsum).symm
    apply hb_quad
    rw [hb_eq, mul_pow, pow_q1_q2 hm, pow_q3_q2 hm, mul_comm]
  exact (finrank_le_of_vanish_frobenius_three hne hvan).trans (by decide)

private lemma finrank_le_three_caseB (hm : Module.finrank F E = 4) (hchar : CharP E 2)
    {b : E} (hb_quad : b ^ (Nat.card F ^ 2) ≠ b)
    {W : Submodule E (Fin 4 → E)} (hW : Module.finrank E W = 2)
    (π : (Fin 4 → E) →ₗ[E] (E × E))
    (hπ : ∀ u : Fin 4 → E, π u = (u 0, u 1))
    (hmap : Module.finrank E (W.map π) = 1) :
    Module.finrank F ((W.restrictScalars F).comap (evasiveFourSpaceMap F E b)) ≤ 3 := by
  let Kπ : Submodule E (Fin 4 → E) := W ⊓ LinearMap.ker π
  have hker_dim : Module.finrank E Kπ = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
    have hrange : LinearMap.range (π.domRestrict W) = W.map π := by
      ext x
      simp [Submodule.mem_map]
    let eKer : LinearMap.ker (π.domRestrict W) ≃ₗ[E] Kπ :=
      { toFun := fun z ↦ ⟨z.val.val, z.val.property, LinearMap.mem_ker.mp z.property⟩
        invFun := fun z ↦ ⟨⟨z.val, z.property.1⟩, LinearMap.mem_ker.mpr z.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [hrange, hmap, hW, eKer.finrank_eq] at hrn
    omega
  obtain ⟨⟨w1, hw1W, hw1_ker⟩, hw1_ne_ker, hw1_span⟩ := finrank_eq_one_iff'.mp hker_dim
  have hw1_ne : w1 ≠ 0 := fun h ↦ hw1_ne_ker (Subtype.ext h)
  have hw1_pi : π w1 = 0 := LinearMap.mem_ker.mp hw1_ker
  rw [hπ] at hw1_pi
  have hw1_0 : w1 0 = 0 := congr_arg Prod.fst hw1_pi
  have hw1_1 : w1 1 = 0 := congr_arg Prod.snd hw1_pi
  have hw1_23 : w1 2 ≠ 0 ∨ w1 3 ≠ 0 := by
    by_contra h
    push Not at h
    apply hw1_ne
    ext i
    fin_cases i
    · exact hw1_0
    · exact hw1_1
    · exact h.1
    · exact h.2
  obtain ⟨v0, hv0_ne, hv0_span⟩ := finrank_eq_one_iff'.mp hmap
  obtain ⟨w0, hw0W, hw0_pi⟩ := Submodule.mem_map.mp v0.property
  have hw0_pi' : (w0 0, w0 1) = v0.val := by rw [← hπ, hw0_pi]
  have hdecomp : ∀ u ∈ W, ∃ c d : E, u = c • w0 + d • w1 := by
    intro u hu
    obtain ⟨c, hc⟩ := hv0_span ⟨π u, Submodule.mem_map_of_mem hu⟩
    have hc' : c • π w0 = π u := by
      have hval := congr_arg Subtype.val hc
      simpa [hw0_pi] using hval
    have hdiff_ker : u - c • w0 ∈ Kπ := by
      refine ⟨W.sub_mem hu (W.smul_mem c hw0W), LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub, map_smul, hc', sub_self]
    obtain ⟨d, hd⟩ := hw1_span ⟨u - c • w0, hdiff_ker⟩
    have hd' : d • w1 = u - c • w0 := congr_arg Subtype.val hd
    exact ⟨c, d, by rw [hd', add_sub_cancel]⟩
  let r2 : E := w1 3
  let r3 : E := w1 2
  have hr : r2 ≠ 0 ∨ r3 ≠ 0 := hw1_23.symm
  have hr_w1 : r2 * w1 2 + r3 * w1 3 = 0 := by
    have _ : CharP E 2 := hchar
    simp only [r2, r3, mul_comm (w1 3) (w1 2)]
    exact CharTwo.add_self_eq_zero _
  by_cases hv0_fst : w0 0 = 0
  · have hw0_1 : w0 1 ≠ 0 := by
      intro h1
      apply hv0_ne
      apply Subtype.ext
      rw [← hw0_pi', hv0_fst, h1]
      rfl
    let r1 : E := (r2 * w0 2 + r3 * w0 3) / w0 1
    refine finrank_le_three_caseB1 hm (r1 := r1) hr ?_ ?_
    · intro p hp
      obtain ⟨c, d, hcd⟩ := hdecomp (evasiveFourSpaceMap F E b p) hp
      have h0 := congr_fun hcd 0
      rw [evasiveFourSpaceMap_apply] at h0
      simpa [hv0_fst, hw1_0] using h0
    · intro p hp
      obtain ⟨c, d, hcd⟩ := hdecomp (evasiveFourSpaceMap F E b p) hp
      have h1 : p.2 = c * w0 1 := by
        simpa [evasiveFourSpaceMap_apply, hw1_1] using congr_fun hcd 1
      have h2 : p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3) = c * w0 2 + d * w1 2 := by
        simpa [evasiveFourSpaceMap_apply] using congr_fun hcd 2
      have h3 : p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3) = c * w0 3 + d * w1 3 := by
        simpa [evasiveFourSpaceMap_apply] using congr_fun hcd 3
      have hlin : r2 * (p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3)) +
          r3 * (p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3)) =
          c * (r2 * w0 2 + r3 * w0 3) := by
        rw [h2, h3]
        linear_combination d * hr_w1
      have hp1 : p.1 = 0 := by
        have h0 := congr_fun hcd 0
        rw [evasiveFourSpaceMap_apply] at h0
        simpa [hv0_fst, hw1_0] using h0
      have _ : Finite F := finite_base F E
      rw [hp1, zero_pow Nat.card_pos.ne', zero_pow (pow_ne_zero 3 Nat.card_pos.ne'),
        zero_add, mul_zero, add_zero] at hlin
      have h_eq : r1 * p.2 = c * (r2 * w0 2 + r3 * w0 3) := by
        rw [h1]
        simp only [r1]
        field_simp [hw0_1]
      have _ : CharP E 2 := hchar
      rw [add_assoc, hlin, h_eq]
      exact CharTwo.add_self_eq_zero _
  · let a : E := w0 1 / w0 0
    let r0 : E := (r2 * w0 2 + r3 * w0 3) / w0 0
    refine finrank_le_three_caseB2 hm hchar (a := a) (r0 := r0) hb_quad hr ?_ ?_
    · intro p hp
      obtain ⟨c, d, hcd⟩ := hdecomp (evasiveFourSpaceMap F E b p) hp
      have h0 : p.1 = c * w0 0 := by
        simpa [evasiveFourSpaceMap_apply, hw1_0] using congr_fun hcd 0
      have h1 : p.2 = c * w0 1 := by
        simpa [evasiveFourSpaceMap_apply, hw1_1] using congr_fun hcd 1
      rw [h0, h1]
      simp only [a]
      field_simp [hv0_fst]
    · intro p hp
      obtain ⟨c, d, hcd⟩ := hdecomp (evasiveFourSpaceMap F E b p) hp
      have h0 : p.1 = c * w0 0 := by
        simpa [evasiveFourSpaceMap_apply, hw1_0] using congr_fun hcd 0
      have h2 : p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3) = c * w0 2 + d * w1 2 := by
        simpa [evasiveFourSpaceMap_apply] using congr_fun hcd 2
      have h3 : p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3) = c * w0 3 + d * w1 3 := by
        simpa [evasiveFourSpaceMap_apply] using congr_fun hcd 3
      have hlin : r2 * (p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3)) +
          r3 * (p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3)) =
          c * (r2 * w0 2 + r3 * w0 3) := by
        rw [h2, h3]
        linear_combination d * hr_w1
      have h_eq : r0 * p.1 = c * (r2 * w0 2 + r3 * w0 3) := by
        rw [h0]
        simp only [r0]
        field_simp [hv0_fst]
      have _ : CharP E 2 := hchar
      rw [add_assoc, hlin, h_eq]
      exact CharTwo.add_self_eq_zero _

private lemma elim_eqs_of_caseC (hm : Module.finrank F E = 4) (hchar : CharP E 2)
    {b c1 c2 d1 d2 x y : E}
    (heq1 : x ^ Nat.card F + y ^ (Nat.card F ^ 3) = c1 * x + c2 * y)
    (heq2 : y ^ Nat.card F + b * x ^ (Nat.card F ^ 3) = d1 * x + d2 * y) :
    (1 + c2 ^ Nat.card F * d2) * y =
      c2 ^ Nat.card F * b * x ^ (Nat.card F ^ 3) + x ^ (Nat.card F ^ 2) +
        c1 ^ Nat.card F * x ^ Nat.card F + c2 ^ Nat.card F * d1 * x ∧
    (1 + c2 * d2 ^ (Nat.card F ^ 3)) * y =
      d1 ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 3) +
        b ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 2) +
        d2 ^ (Nat.card F ^ 3) * x ^ Nat.card F +
        d2 ^ (Nat.card F ^ 3) * c1 * x := by
  have h2 : (2 : E) = 0 := by
    have _ : CharP E 2 := hchar
    exact CharP.cast_eq_zero E 2
  have h1p : x ^ (Nat.card F ^ 2) + y =
      c1 ^ Nat.card F * x ^ Nat.card F + c2 ^ Nat.card F * y ^ Nat.card F := by
    have h := congr_arg (fun z : E ↦ z ^ Nat.card F) heq1
    rw [add_pow_q1, add_pow_q1, mul_pow, mul_pow, pow_q1_q1, pow_q3_q1 hm] at h
    exact h
  have hyq : y ^ Nat.card F = b * x ^ (Nat.card F ^ 3) + d1 * x + d2 * y := by
    linear_combination heq2 - (b * x ^ (Nat.card F ^ 3)) * h2
  have h2p : y + b ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 2) =
      d1 ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 3) +
        d2 ^ (Nat.card F ^ 3) * y ^ (Nat.card F ^ 3) := by
    have h := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 3)) heq2
    rw [add_pow_q (F := F) 3, add_pow_q (F := F) 3, mul_pow, mul_pow, mul_pow,
      pow_q1_q3 hm, pow_q3_q3 hm] at h
    exact h
  have hyq3 : y ^ (Nat.card F ^ 3) = x ^ Nat.card F + c1 * x + c2 * y := by
    linear_combination heq1 - (x ^ Nat.card F) * h2
  constructor
  · rw [hyq] at h1p
    linear_combination h1p + (c2 ^ Nat.card F * d2 * y - x ^ (Nat.card F ^ 2)) * h2
  · rw [hyq3] at h2p
    linear_combination
      h2p + (d2 ^ (Nat.card F ^ 3) * c2 * y - b ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 2)) * h2

private lemma finrank_le_three_caseC1 (hm : Module.finrank F E = 4) (hchar : CharP E 2)
    {b c1 c2 d1 d2 : E}
    (hb_quad : b ^ (Nat.card F ^ 2) ≠ b)
    (hb_norm : 2 < Nat.card F → Algebra.norm F b ≠ 1)
    {K : Submodule F (E × E)}
    (hK1 : ∀ p ∈ K, p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3) = c1 * p.1 + c2 * p.2)
    (hK2 : ∀ p ∈ K, p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3) = d1 * p.1 + d2 * p.2)
    (hD : 1 + c2 ^ Nat.card F * d2 = 0) :
    Module.finrank F K ≤ 3 := by
  have _ : Finite F := finite_base F E
  have h2 : (2 : E) = 0 := by
    have _ : CharP E 2 := hchar
    exact CharP.cast_eq_zero E 2
  have hb0 : b ≠ 0 := fun h ↦ hb_quad (by rw [h, zero_pow (pow_ne_zero 2 Nat.card_pos.ne')])
  have hc2d2 : c2 ^ Nat.card F * d2 = 1 :=
    ((charTwo_add_eq_zero_iff hchar _ _).mp hD).symm
  have hc2q_ne : c2 ^ Nat.card F ≠ 0 := left_ne_zero_of_mul_eq_one hc2d2
  have hD3 : 1 + c2 * d2 ^ (Nat.card F ^ 3) = 0 := by
    have h := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 3)) hD
    rw [add_pow_q (F := F) 3, one_pow, mul_pow, pow_q1_q3 hm,
      zero_pow (pow_ne_zero 3 Nat.card_pos.ne')] at h
    exact h
  let p1 : K →ₗ[F] E := (LinearMap.fst F E E).comp K.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker p1
  have hker_le : Module.finrank F (LinearMap.ker p1) ≤ 1 := by
    let p2 : LinearMap.ker p1 →ₗ[F] E :=
      (LinearMap.snd F E E).comp (K.subtype.comp (LinearMap.ker p1).subtype)
    have hp2_inj : Function.Injective p2 := by
      intro ⟨⟨u, hu⟩, huk⟩ ⟨⟨v, hv⟩, hvk⟩ h
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext ((LinearMap.mem_ker.mp huk).trans (LinearMap.mem_ker.mp hvk).symm) h
    rw [(LinearMap.finrank_range_of_inj hp2_inj).symm]
    refine finrank_le_of_vanish_frobenius_two (a0 := d2) (Or.inr one_ne_zero) ?_
    rintro _ ⟨⟨⟨u, hu⟩, huk⟩, rfl⟩
    change d2 * u.2 + 1 * u.2 ^ Nat.card F = 0
    have hx0 : u.1 = 0 := LinearMap.mem_ker.mp huk
    have heq := hK2 u hu
    simp only [hx0, zero_pow (pow_ne_zero 3 Nat.card_pos.ne'), mul_zero, add_zero, zero_add] at heq
    linear_combination heq + (d2 * u.2) * h2
  have hPQ : ∀ x ∈ LinearMap.range p1,
      (c2 ^ Nat.card F * d1 * x + c1 ^ Nat.card F * x ^ Nat.card F +
        1 * x ^ (Nat.card F ^ 2) + (c2 ^ Nat.card F * b) * x ^ (Nat.card F ^ 3) = 0) ∧
      (d2 ^ (Nat.card F ^ 3) * c1 * x + d2 ^ (Nat.card F ^ 3) * x ^ Nat.card F +
        b ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 2) +
        d1 ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 3) = 0) := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    change (c2 ^ Nat.card F * d1 * u.1 + c1 ^ Nat.card F * u.1 ^ Nat.card F +
        1 * u.1 ^ (Nat.card F ^ 2) + (c2 ^ Nat.card F * b) * u.1 ^ (Nat.card F ^ 3) = 0) ∧
      (d2 ^ (Nat.card F ^ 3) * c1 * u.1 + d2 ^ (Nat.card F ^ 3) * u.1 ^ Nat.card F +
        b ^ (Nat.card F ^ 3) * u.1 ^ (Nat.card F ^ 2) +
        d1 ^ (Nat.card F ^ 3) * u.1 ^ (Nat.card F ^ 3) = 0)
    obtain ⟨h3, h4⟩ := elim_eqs_of_caseC hm hchar (hK1 u hu) (hK2 u hu)
    rw [hD, zero_mul] at h3
    rw [hD3, zero_mul] at h4
    exact ⟨by linear_combination -h3, by linear_combination -h4⟩
  have hrange_le : Module.finrank F (LinearMap.range p1) ≤ 3 :=
    finrank_le_of_vanish_frobenius_four (Or.inr (Or.inr (Or.inl one_ne_zero)))
      (fun x hx ↦ (hPQ x hx).1)
  by_cases hsmall : Module.finrank F (LinearMap.ker p1) = 0 ∨
      Module.finrank F (LinearMap.range p1) ≤ 2
  · rcases hsmall with h | h <;> omega
  push Not at hsmall
  have hker_eq : Module.finrank F (LinearMap.ker p1) = 1 := by omega
  have hrange_eq : Module.finrank F (LinearMap.range p1) = 3 := by omega
  exfalso
  obtain ⟨⟨⟨⟨x0, y0⟩, hxy0⟩, hx0k⟩, hy0_ne_pair⟩ : ∃ z : LinearMap.ker p1, z ≠ 0 := by
    have hne : LinearMap.ker p1 ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_eq; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congr_arg Subtype.val h)⟩
  have hx0 : x0 = 0 := LinearMap.mem_ker.mp hx0k
  have hy0_ne : y0 ≠ 0 := by
    intro h0; apply hy0_ne_pair; apply Subtype.ext; apply Subtype.ext; exact Prod.ext hx0 h0
  have hd2_y0 : d2 = y0 ^ Nat.card F / y0 := by
    have heq := hK2 (x0, y0) hxy0
    simp only [hx0, zero_pow (pow_ne_zero 3 Nat.card_pos.ne'), mul_zero, add_zero, zero_add] at heq
    exact (eq_div_iff hy0_ne).mpr heq.symm
  have hc2q_y0 : c2 ^ Nat.card F = y0 / y0 ^ Nat.card F := by
    have hmul : c2 ^ Nat.card F * (y0 ^ Nat.card F / y0) = 1 := by rw [← hd2_y0, hc2d2]
    have hy0q_ne : y0 ^ Nat.card F ≠ 0 := pow_ne_zero _ hy0_ne
    have h1 : c2 ^ Nat.card F * y0 ^ Nat.card F = y0 := by
      have := congr_arg (· * y0) hmul
      simpa [mul_assoc, div_mul_cancel₀ _ hy0_ne] using this
    exact (eq_div_iff hy0q_ne).mpr h1
  have hnorm_c2 : Algebra.norm F c2 = 1 := by
    have hnorm_c2q : Algebra.norm F (c2 ^ Nat.card F) = 1 := by
      rw [hc2q_y0]; exact norm_div_pow_q_eq_one hm hy0_ne
    apply (algebraMap F E).injective
    rw [map_one]
    have h1 : algebraMap F E (Algebra.norm F (c2 ^ Nat.card F)) =
        algebraMap F E (Algebra.norm F c2) := by
      rw [algebraMap_norm_eq_mul_four (F := F) hm, algebraMap_norm_eq_mul_four (F := F) hm,
        pow_q1_q1, pow_q1_q2 hm, pow_q1_q3 hm]
      ring
    rw [← h1, hnorm_c2q, map_one]
  have hR_van : ∀ x ∈ LinearMap.range p1,
      (d1 ^ (Nat.card F ^ 3) * (c2 ^ Nat.card F * d1) +
        c2 ^ Nat.card F * b * (d2 ^ (Nat.card F ^ 3) * c1)) * x +
      (d1 ^ (Nat.card F ^ 3) * c1 ^ Nat.card F +
        c2 ^ Nat.card F * b * d2 ^ (Nat.card F ^ 3)) * x ^ Nat.card F +
      (d1 ^ (Nat.card F ^ 3) + c2 ^ Nat.card F * b * b ^ (Nat.card F ^ 3)) *
        x ^ (Nat.card F ^ 2) = 0 := by
    intro x hx
    obtain ⟨hP, hQ⟩ := hPQ x hx
    linear_combination
      d1 ^ (Nat.card F ^ 3) * hP + (c2 ^ Nat.card F * b) * hQ -
        (d1 ^ (Nat.card F ^ 3) * (c2 ^ Nat.card F * b) * x ^ (Nat.card F ^ 3)) * h2
  obtain ⟨hr0, hr1, hr2⟩ := coeffs_eq_zero_of_vanish_frobenius_three hrange_eq hR_van
  have hd1q3 : d1 ^ (Nat.card F ^ 3) = c2 ^ Nat.card F * b * b ^ (Nat.card F ^ 3) :=
    (charTwo_add_eq_zero_iff hchar _ _).mp hr2
  have hd1 : d1 = c2 ^ (Nat.card F ^ 2) * b ^ Nat.card F * b := by
    have h := congr_arg (fun z : E ↦ z ^ Nat.card F) hd1q3
    rw [mul_pow, mul_pow, pow_q3_q1 hm, pow_q1_q1, pow_q3_q1 hm] at h
    exact h
  have hc1_eq : b ^ (Nat.card F ^ 3) * c1 ^ Nat.card F = d2 ^ (Nat.card F ^ 3) := by
    rw [hd1q3] at hr1
    have hfac : (c2 ^ Nat.card F * b) *
        (b ^ (Nat.card F ^ 3) * c1 ^ Nat.card F + d2 ^ (Nat.card F ^ 3)) = 0 := by
      linear_combination hr1
    exact (charTwo_add_eq_zero_iff hchar _ _).mp
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc2q_ne hb0))
  have hc1 : b ^ (Nat.card F ^ 2) * c1 = d2 ^ (Nat.card F ^ 2) := by
    have h := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 3)) hc1_eq
    rw [mul_pow, pow_q3_q3 hm, pow_q1_q3 hm, pow_q3_q3 hm] at h
    exact h
  have hnorm_b : Algebra.norm F b = 1 := by
    have hr0' : c2 ^ Nat.card F * (d1 ^ (Nat.card F ^ 3) * d1 +
        b * d2 ^ (Nat.card F ^ 3) * c1) = 0 := by linear_combination hr0
    have hmid : d1 ^ (Nat.card F ^ 3) * d1 = b * d2 ^ (Nat.card F ^ 3) * c1 :=
      (charTwo_add_eq_zero_iff hchar _ _).mp ((mul_eq_zero.mp hr0').resolve_left hc2q_ne)
    have hmid2 : b ^ (Nat.card F ^ 2) * (d1 ^ (Nat.card F ^ 3) * d1) =
        b * d2 ^ (Nat.card F ^ 3) * d2 ^ (Nat.card F ^ 2) := by
      calc b ^ (Nat.card F ^ 2) * (d1 ^ (Nat.card F ^ 3) * d1)
          = b ^ (Nat.card F ^ 2) * (b * d2 ^ (Nat.card F ^ 3) * c1) := by rw [hmid]
        _ = b * d2 ^ (Nat.card F ^ 3) * (b ^ (Nat.card F ^ 2) * c1) := by ring
        _ = b * d2 ^ (Nat.card F ^ 3) * d2 ^ (Nat.card F ^ 2) := by rw [hc1]
    rw [hd1q3, hd1] at hmid2
    have hd2q3 : c2 * d2 ^ (Nat.card F ^ 3) = 1 :=
      ((charTwo_add_eq_zero_iff hchar _ _).mp hD3).symm
    have hd2q2 : c2 ^ (Nat.card F ^ 3) * d2 ^ (Nat.card F ^ 2) = 1 := by
      have h := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 3)) hd2q3
      rwa [mul_pow, one_pow, pow_q3_q3 hm] at h
    have hnorm_prod :
        b * ((c2 * c2 ^ Nat.card F * c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3)) *
          (b * b ^ Nat.card F * b ^ (Nat.card F ^ 2) * b ^ (Nat.card F ^ 3))) = b := by
      calc b * ((c2 * c2 ^ Nat.card F * c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3)) *
            (b * b ^ Nat.card F * b ^ (Nat.card F ^ 2) * b ^ (Nat.card F ^ 3)))
          = (c2 * c2 ^ (Nat.card F ^ 3)) *
              (b ^ (Nat.card F ^ 2) *
                (c2 ^ Nat.card F * b * b ^ (Nat.card F ^ 3) *
                  (c2 ^ (Nat.card F ^ 2) * b ^ Nat.card F * b))) := by ring
        _ = (c2 * c2 ^ (Nat.card F ^ 3)) *
              (b * d2 ^ (Nat.card F ^ 3) * d2 ^ (Nat.card F ^ 2)) := by rw [hmid2]
        _ = b * (c2 * d2 ^ (Nat.card F ^ 3)) *
              (c2 ^ (Nat.card F ^ 3) * d2 ^ (Nat.card F ^ 2)) := by ring
        _ = b := by rw [hd2q3, hd2q2, mul_one, mul_one]
    have hprod1 :
        (c2 * c2 ^ Nat.card F * c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3)) *
          (b * b ^ Nat.card F * b ^ (Nat.card F ^ 2) * b ^ (Nat.card F ^ 3)) = 1 :=
      mul_left_cancel₀ hb0 (by simpa [mul_one] using hnorm_prod)
    apply (algebraMap F E).injective
    rw [map_one, algebraMap_norm_eq_mul_four (F := F) hm]
    have hc2_norm_e :
        c2 * c2 ^ Nat.card F * c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3) = 1 := by
      rw [← algebraMap_norm_eq_mul_four (F := F) hm, hnorm_c2, map_one]
    rwa [hc2_norm_e, one_mul] at hprod1
  by_cases hq2 : 2 < Nat.card F
  · exact hb_norm hq2 hnorm_b
  · have hq_eq : Nat.card F = 2 := by have : 1 < Nat.card F := Finite.one_lt_card; omega
    have hy0q_ne : y0 ^ Nat.card F ≠ 0 := pow_ne_zero _ hy0_ne
    have hy0q2_ne : y0 ^ (Nat.card F ^ 2) ≠ 0 := pow_ne_zero _ hy0_ne
    have hc2q2_y0 : c2 ^ (Nat.card F ^ 2) = y0 ^ Nat.card F / y0 ^ (Nat.card F ^ 2) := by
      have h := congr_arg (fun z : E ↦ z ^ Nat.card F) hc2q_y0
      rwa [div_pow, pow_q1_q1, pow_q1_q1] at h
    let w : E := b ^ Nat.card F * (1 + b) / y0 ^ (Nat.card F ^ 2)
    have hw_eq : w = b ^ Nat.card F / y0 ^ (Nat.card F ^ 2) + d1 / y0 ^ Nat.card F := by
      rw [hd1, hc2q2_y0]
      simp only [w]
      field_simp [hy0q_ne, hy0q2_ne]
    have hT_van : ∀ x ∈ LinearMap.range p1,
        w * x + w ^ Nat.card F * x ^ Nat.card F +
          w ^ (Nat.card F ^ 2) * x ^ (Nat.card F ^ 2) +
          w ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 3) = 0 := by
      rintro _ ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
      change w * x + w ^ Nat.card F * x ^ Nat.card F +
        w ^ (Nat.card F ^ 2) * x ^ (Nat.card F ^ 2) +
        w ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 3) = 0
      have h_eq := hK2 (x, y) hxy
      have hdiv : (y / y0) ^ Nat.card F + y / y0 =
          (b / y0 ^ Nat.card F) * x ^ (Nat.card F ^ 3) + (d1 / y0 ^ Nat.card F) * x := by
        rw [div_pow]
        have hstep : y ^ Nat.card F + d2 * y = b * x ^ (Nat.card F ^ 3) + d1 * x := by
          linear_combination h_eq + (d2 * y - b * x ^ (Nat.card F ^ 3)) * h2
        rw [hd2_y0] at hstep
        have hdiv' := congr_arg (· / y0 ^ Nat.card F) hstep
        field_simp [hy0_ne, hy0q_ne] at hdiv' ⊢
        linear_combination hdiv'
      let Tr : E → E := fun z ↦
        z + z ^ Nat.card F + z ^ (Nat.card F ^ 2) + z ^ (Nat.card F ^ 3)
      have hTr_add : ∀ u v : E, Tr (u + v) = Tr u + Tr v := by
        intro u v
        simp only [Tr, add_pow_q1, add_pow_q (F := F) 2, add_pow_q (F := F) 3]
        ring
      have hTr_pow : ∀ u : E, Tr (u ^ Nat.card F) = Tr u := by
        intro u
        simp only [Tr, pow_q1_q1, pow_q1_q2 hm, pow_q1_q3 hm]
        ring
      have hTr_lhs : Tr ((y / y0) ^ Nat.card F + y / y0) = 0 := by
        rw [hTr_add, hTr_pow]
        have _ : CharP E 2 := hchar
        exact CharTwo.add_self_eq_zero _
      have hTr_rhs1 : Tr ((b / y0 ^ Nat.card F) * x ^ (Nat.card F ^ 3)) =
          Tr ((b ^ Nat.card F / y0 ^ (Nat.card F ^ 2)) * x) := by
        rw [← hTr_pow ((b / y0 ^ Nat.card F) * x ^ (Nat.card F ^ 3))]
        congr 1
        rw [mul_pow, div_pow, pow_q1_q1, pow_q3_q1 hm]
      have hTr_wx : Tr (w * x) = 0 := by
        have h := congr_arg Tr hdiv
        rw [hTr_lhs, hTr_add, hTr_rhs1, ← hTr_add, ← add_mul, ← hw_eq] at h
        exact h.symm
      simpa only [Tr, mul_pow] using hTr_wx
    have hS_van : ∀ x ∈ LinearMap.range p1,
        (w ^ (Nat.card F ^ 3) * (c2 ^ Nat.card F * d1) + c2 ^ Nat.card F * b * w) * x +
        (w ^ (Nat.card F ^ 3) * c1 ^ Nat.card F + c2 ^ Nat.card F * b * w ^ Nat.card F) *
          x ^ Nat.card F +
        (w ^ (Nat.card F ^ 3) + c2 ^ Nat.card F * b * w ^ (Nat.card F ^ 2)) *
          x ^ (Nat.card F ^ 2) = 0 := by
      intro x hx
      linear_combination
        w ^ (Nat.card F ^ 3) * (hPQ x hx).1 + (c2 ^ Nat.card F * b) * hT_van x hx -
          (w ^ (Nat.card F ^ 3) * (c2 ^ Nat.card F * b) * x ^ (Nat.card F ^ 3)) * h2
    obtain ⟨_, _, hs2⟩ := coeffs_eq_zero_of_vanish_frobenius_three hrange_eq hS_van
    have hw_rel : w ^ (Nat.card F ^ 3) = c2 ^ Nat.card F * b * w ^ (Nat.card F ^ 2) :=
      (charTwo_add_eq_zero_iff hchar _ _).mp hs2
    have hw3 : w ^ (Nat.card F ^ 3) = b * (1 + b) ^ (Nat.card F ^ 3) / y0 ^ Nat.card F := by
      simp only [w, div_pow, mul_pow, pow_q1_q3 hm, pow_q2_q3 hm]
    have hw2 : w ^ (Nat.card F ^ 2) =
        b ^ (Nat.card F ^ 3) * (1 + b) ^ (Nat.card F ^ 2) / y0 := by
      simp only [w, div_pow, mul_pow, pow_q1_q2 hm, pow_q2_q2 hm]
    rw [hw3, hw2, hc2q_y0] at hw_rel
    have hrel1 : (1 + b) ^ (Nat.card F ^ 3) =
        b ^ (Nat.card F ^ 3) * (1 + b) ^ (Nat.card F ^ 2) := by
      have hmul : b / y0 ^ Nat.card F * (1 + b) ^ (Nat.card F ^ 3) =
          b / y0 ^ Nat.card F * (b ^ (Nat.card F ^ 3) * (1 + b) ^ (Nat.card F ^ 2)) := by
        field_simp [hy0_ne, hy0q_ne] at hw_rel ⊢
        linear_combination hw_rel
      exact mul_left_cancel₀ (div_ne_zero hb0 hy0q_ne) hmul
    have hrel2 : (1 + b) ^ Nat.card F = b ^ Nat.card F * (1 + b) := by
      have h := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 2)) hrel1
      rwa [mul_pow, pow_q3_q2 hm, pow_q3_q2 hm, pow_q2_q2 hm] at h
    rw [hq_eq] at hrel2 hb_quad
    have hb3 : b ^ 3 = 1 := by linear_combination -hrel2 + b * h2
    apply hb_quad
    have hb4 : b ^ 4 = b := by
      calc b ^ 4 = b ^ 3 * b := by ring
        _ = 1 * b := by rw [hb3]
        _ = b := one_mul b
    simpa using hb4

private lemma finrank_le_three_caseC2 (hm : Module.finrank F E = 4) (hchar : CharP E 2)
    {b c1 c2 d1 d2 : E}
    (hb_quad : b ^ (Nat.card F ^ 2) ≠ b)
    (hb_norm : 2 < Nat.card F → Algebra.norm F b ≠ 1)
    {K : Submodule F (E × E)}
    (hK1 : ∀ p ∈ K, p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3) = c1 * p.1 + c2 * p.2)
    (hK2 : ∀ p ∈ K, p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3) = d1 * p.1 + d2 * p.2)
    (hD : 1 + c2 ^ Nat.card F * d2 ≠ 0) :
    Module.finrank F K ≤ 3 := by
  have _ : Finite F := finite_base F E
  set D : E := 1 + c2 ^ Nat.card F * d2
  let u3 : E := c2 ^ Nat.card F * b / D
  let u2 : E := 1 / D
  let u1 : E := c1 ^ Nat.card F / D
  let u0 : E := c2 ^ Nat.card F * d1 / D
  have hy_eq : ∀ p ∈ K,
      p.2 = u3 * p.1 ^ (Nat.card F ^ 3) + u2 * p.1 ^ (Nat.card F ^ 2) +
        u1 * p.1 ^ Nat.card F + u0 * p.1 := by
    intro p hp
    have h3 := (elim_eqs_of_caseC hm hchar (hK1 p hp) (hK2 p hp)).1
    have hmul : D * p.2 = D * (u3 * p.1 ^ (Nat.card F ^ 3) + u2 * p.1 ^ (Nat.card F ^ 2) +
        u1 * p.1 ^ Nat.card F + u0 * p.1) := by
      simp only [u3, u2, u1, u0]
      field_simp [hD]
      linear_combination h3
    exact mul_left_cancel₀ hD hmul
  let p1 : K →ₗ[F] E := (LinearMap.fst F E E).comp K.subtype
  have hp1_inj : Function.Injective p1 := by
    intro ⟨v1, hv1⟩ ⟨v2, hv2⟩ h
    change v1.1 = v2.1 at h
    apply Subtype.ext
    refine Prod.ext h ?_
    rw [hy_eq v1 hv1, hy_eq v2 hv2, h]
  have hle4 : Module.finrank F K ≤ 4 := by
    calc Module.finrank F K
        = Module.finrank F (LinearMap.range p1) := (LinearMap.finrank_range_of_inj hp1_inj).symm
      _ ≤ Module.finrank F E := Submodule.finrank_le _
      _ = 4 := hm
  by_contra hgt
  have hdim4 : Module.finrank F K = 4 := by omega
  have hrange_top : LinearMap.range p1 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hp1_inj, hdim4, hm]
  have hfor : ∀ x : E,
      let y := u3 * x ^ (Nat.card F ^ 3) + u2 * x ^ (Nat.card F ^ 2) +
        u1 * x ^ Nat.card F + u0 * x
      x ^ Nat.card F + y ^ (Nat.card F ^ 3) = c1 * x + c2 * y ∧
        y ^ Nat.card F + b * x ^ (Nat.card F ^ 3) = d1 * x + d2 * y := by
    intro x
    have hx_mem : x ∈ LinearMap.range p1 := by rw [hrange_top]; trivial
    obtain ⟨⟨p, hp⟩, hp1⟩ := hx_mem
    have hy := hy_eq p hp
    have h1 := hK1 p hp
    have h2 := hK2 p hp
    change p.1 = x at hp1
    rw [hp1] at hy h1 h2
    rw [hy] at h1 h2
    exact ⟨h1, h2⟩
  have h2 : (2 : E) = 0 := by
    have _ : CharP E 2 := hchar
    exact CharP.cast_eq_zero E 2
  have hcoeff1 : ∀ x : E,
      (u1 ^ (Nat.card F ^ 3) + c1 + c2 * u0) * x +
      (u2 ^ (Nat.card F ^ 3) + 1 + c2 * u1) * x ^ Nat.card F +
      (u3 ^ (Nat.card F ^ 3) + c2 * u2) * x ^ (Nat.card F ^ 2) +
      (u0 ^ (Nat.card F ^ 3) + c2 * u3) * x ^ (Nat.card F ^ 3) = 0 := by
    intro x
    have h1 := (hfor x).1
    have hy3 : (u3 * x ^ (Nat.card F ^ 3) + u2 * x ^ (Nat.card F ^ 2) +
        u1 * x ^ Nat.card F + u0 * x) ^ (Nat.card F ^ 3) =
        u3 ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 2) +
        u2 ^ (Nat.card F ^ 3) * x ^ Nat.card F +
        u1 ^ (Nat.card F ^ 3) * x +
        u0 ^ (Nat.card F ^ 3) * x ^ (Nat.card F ^ 3) := by
      rw [add_pow_q (F := F) 3, add_pow_q (F := F) 3, add_pow_q (F := F) 3,
        mul_pow, mul_pow, mul_pow, mul_pow, pow_q3_q3 hm, pow_q2_q3 hm, pow_q1_q3 hm]
    rw [hy3] at h1
    linear_combination
      h1 + (c1 * x + c2 * (u3 * x ^ (Nat.card F ^ 3) + u2 * x ^ (Nat.card F ^ 2) +
        u1 * x ^ Nat.card F + u0 * x)) * h2
  have hcoeff2 : ∀ x : E,
      (u3 ^ Nat.card F + d1 + d2 * u0) * x +
      (u0 ^ Nat.card F + d2 * u1) * x ^ Nat.card F +
      (u1 ^ Nat.card F + d2 * u2) * x ^ (Nat.card F ^ 2) +
      (u2 ^ Nat.card F + b + d2 * u3) * x ^ (Nat.card F ^ 3) = 0 := by
    intro x
    have h1 := (hfor x).2
    have hy1 : (u3 * x ^ (Nat.card F ^ 3) + u2 * x ^ (Nat.card F ^ 2) +
        u1 * x ^ Nat.card F + u0 * x) ^ Nat.card F =
        u3 ^ Nat.card F * x +
        u2 ^ Nat.card F * x ^ (Nat.card F ^ 3) +
        u1 ^ Nat.card F * x ^ (Nat.card F ^ 2) +
        u0 ^ Nat.card F * x ^ Nat.card F := by
      rw [add_pow_q1, add_pow_q1, add_pow_q1, mul_pow, mul_pow, mul_pow, mul_pow,
        pow_q3_q1 hm, pow_q2_q1 hm, pow_q1_q1]
    rw [hy1] at h1
    linear_combination
      h1 + (d1 * x + d2 * (u3 * x ^ (Nat.card F ^ 3) + u2 * x ^ (Nat.card F ^ 2) +
        u1 * x ^ Nat.card F + u0 * x)) * h2
  obtain ⟨_, _, h1_2, h1_3⟩ := eq_zero_of_forall_four_frobenius hm _ _ _ _ hcoeff1
  obtain ⟨_, h2_1, h2_2, h2_3⟩ := eq_zero_of_forall_four_frobenius hm _ _ _ _ hcoeff2
  by_cases hc2 : c2 = 0
  · have hD1 : D = 1 := by simp [D, hc2, zero_pow Nat.card_pos.ne']
    have hu2 : u2 = 1 := by simp [u2, hD1]
    have hu3 : u3 = 0 := by simp [u3, hc2, zero_pow Nat.card_pos.ne']
    rw [hu2, hu3, one_pow, mul_zero, add_zero] at h2_3
    have hb1 : b = 1 := ((charTwo_add_eq_zero_iff hchar _ _).mp h2_3).symm
    exact hb_quad (by rw [hb1, one_pow])
  · have hDq_ne : D ^ Nat.card F ≠ 0 := pow_ne_zero _ hD
    have hDq3_ne : D ^ (Nat.card F ^ 3) ≠ 0 := pow_ne_zero _ hD
    have hbD : b * D ^ Nat.card F = D := by
      have h1_2' : u3 ^ (Nat.card F ^ 3) = c2 * u2 :=
        (charTwo_add_eq_zero_iff hchar _ _).mp h1_2
      simp only [u3, u2, div_pow, mul_pow, pow_q1_q3 hm] at h1_2'
      have hdiv := mul_left_cancel₀ hc2
        (show c2 * (b ^ (Nat.card F ^ 3) / D ^ (Nat.card F ^ 3)) = c2 * (1 / D) by
          linear_combination h1_2')
      have hmul : b ^ (Nat.card F ^ 3) * D = D ^ (Nat.card F ^ 3) := by
        field_simp [hD, hDq3_ne] at hdiv
        exact hdiv
      have hp := congr_arg (fun z : E ↦ z ^ Nat.card F) hmul
      rwa [mul_pow, pow_q3_q1 hm, pow_q3_q1 hm] at hp
    have hb_eq_div : b = D / D ^ Nat.card F := (eq_div_iff hDq_ne).mpr hbD
    have hnorm_b : Algebra.norm F b = 1 := by
      rw [hb_eq_div]; exact norm_div_pow_q_eq_one hm hD
    by_cases hq2 : 2 < Nat.card F
    · exact hb_norm hq2 hnorm_b
    · have hq_eq : Nat.card F = 2 := by have : 1 < Nat.card F := Finite.one_lt_card; omega
      have hd1_rel : d1 ^ Nat.card F * D ^ (Nat.card F ^ 3) =
          c2 ^ (Nat.card F ^ 3) * D ^ Nat.card F := by
        have h1_3' : u0 ^ (Nat.card F ^ 3) = c2 * u3 :=
          (charTwo_add_eq_zero_iff hchar _ _).mp h1_3
        simp only [u0, u3, div_pow, mul_pow, pow_q1_q3 hm] at h1_3'
        rw [hb_eq_div] at h1_3'
        have hdiv := mul_left_cancel₀ hc2
          (show c2 * (d1 ^ (Nat.card F ^ 3) / D ^ (Nat.card F ^ 3)) =
              c2 * (c2 ^ Nat.card F * (D / D ^ Nat.card F) / D) by linear_combination h1_3')
        have hmul : d1 ^ (Nat.card F ^ 3) * D ^ Nat.card F =
            c2 ^ Nat.card F * D ^ (Nat.card F ^ 3) := by
          field_simp [hD, hDq_ne, hDq3_ne] at hdiv
          linear_combination hdiv
        have hp := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 2)) hmul
        rwa [mul_pow, mul_pow, pow_q3_q2 hm, pow_q1_q2 hm, pow_q1_q2 hm, pow_q3_q2 hm] at hp
      have hc1_rel : c1 ^ Nat.card F * D ^ (Nat.card F ^ 3) =
          d2 ^ (Nat.card F ^ 3) * D := by
        have h2_2' : u1 ^ Nat.card F = d2 * u2 :=
          (charTwo_add_eq_zero_iff hchar _ _).mp h2_2
        simp only [u1, u2, div_pow, pow_q1_q1] at h2_2'
        have hmul : c1 ^ (Nat.card F ^ 2) * D = d2 * D ^ Nat.card F := by
          field_simp [hD, hDq_ne] at h2_2'
          linear_combination h2_2'
        have hp := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 3)) hmul
        rwa [mul_pow, mul_pow, pow_q2_q3 hm, pow_q1_q3 hm] at hp
      have hc2_d2_eq : c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3) =
          d2 * d2 ^ (Nat.card F ^ 3) := by
        have h2_1' : u0 ^ Nat.card F = d2 * u1 :=
          (charTwo_add_eq_zero_iff hchar _ _).mp h2_1
        simp only [u0, u1, div_pow, mul_pow, pow_q1_q1] at h2_1'
        have hmul : c2 ^ (Nat.card F ^ 2) * d1 ^ Nat.card F * D =
            d2 * c1 ^ Nat.card F * D ^ Nat.card F := by
          field_simp [hD, hDq_ne] at h2_1'
          linear_combination h2_1'
        have hmul2 : (D * D ^ Nat.card F) * (c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3)) =
            (D * D ^ Nat.card F) * (d2 * d2 ^ (Nat.card F ^ 3)) := by
          calc (D * D ^ Nat.card F) * (c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3))
              = c2 ^ (Nat.card F ^ 2) * (c2 ^ (Nat.card F ^ 3) * D ^ Nat.card F) * D := by ring
            _ = c2 ^ (Nat.card F ^ 2) * (d1 ^ Nat.card F * D ^ (Nat.card F ^ 3)) * D := by
                rw [← hd1_rel]
            _ = (c2 ^ (Nat.card F ^ 2) * d1 ^ Nat.card F * D) * D ^ (Nat.card F ^ 3) := by ring
            _ = (d2 * c1 ^ Nat.card F * D ^ Nat.card F) * D ^ (Nat.card F ^ 3) := by rw [hmul]
            _ = d2 * (c1 ^ Nat.card F * D ^ (Nat.card F ^ 3)) * D ^ Nat.card F := by ring
            _ = d2 * (d2 ^ (Nat.card F ^ 3) * D) * D ^ Nat.card F := by rw [hc1_rel]
            _ = (D * D ^ Nat.card F) * (d2 * d2 ^ (Nat.card F ^ 3)) := by ring
        exact mul_left_cancel₀ (mul_ne_zero hD hDq_ne) hmul2
      have hnorm_c2_eq : algebraMap F E (Algebra.norm F c2) =
          (1 + D) * (1 + D) ^ (Nat.card F ^ 3) := by
        rw [algebraMap_norm_eq_mul_four (F := F) hm]
        have hc2d2_D : c2 ^ Nat.card F * d2 = 1 + D := by linear_combination -h2
        have hc2d2_D3 : c2 * d2 ^ (Nat.card F ^ 3) = (1 + D) ^ (Nat.card F ^ 3) := by
          have h := congr_arg (fun z : E ↦ z ^ (Nat.card F ^ 3)) hc2d2_D
          rwa [mul_pow, pow_q1_q3 hm] at h
        calc c2 * c2 ^ Nat.card F * c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3)
            = (c2 * c2 ^ Nat.card F) * (c2 ^ (Nat.card F ^ 2) * c2 ^ (Nat.card F ^ 3)) := by ring
          _ = (c2 * c2 ^ Nat.card F) * (d2 * d2 ^ (Nat.card F ^ 3)) := by rw [hc2_d2_eq]
          _ = (c2 ^ Nat.card F * d2) * (c2 * d2 ^ (Nat.card F ^ 3)) := by ring
          _ = (1 + D) * (1 + D) ^ (Nat.card F ^ 3) := by rw [hc2d2_D, hc2d2_D3]
      have hnorm_c2_one : Algebra.norm F c2 = 1 := by
        have hne : Algebra.norm F c2 ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hc2
        let _ : Fintype F := Fintype.ofFinite F
        have hcard : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
        simpa [hcard] using FiniteField.pow_card_sub_one_eq_one (Algebra.norm F c2) hne
      rw [hnorm_c2_one, map_one, hq_eq] at hnorm_c2_eq
      have hpow9 : (1 + D) ^ 9 = 1 := by linear_combination -hnorm_c2_eq
      have h1D_ne : 1 + D ≠ 0 := fun h0 ↦
        zero_ne_one (by rwa [h0, zero_pow (by decide)] at hpow9)
      let _ : Fintype E := Fintype.ofFinite E
      have hcardE : Fintype.card E = 16 := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hm, hq_eq]
        norm_num
      have hpow15 : (1 + D) ^ 15 = 1 := by
        simpa [hcardE] using FiniteField.pow_card_sub_one_eq_one (1 + D) h1D_ne
      have hpow3 : (1 + D) ^ 3 = 1 := by
        have h18 : (1 + D) ^ 18 = 1 := by
          calc (1 + D) ^ 18 = ((1 + D) ^ 9) ^ 2 := by ring
            _ = 1 ^ 2 := by rw [hpow9]
            _ = 1 := one_pow 2
        calc (1 + D) ^ 3 = 1 * (1 + D) ^ 3 := (one_mul _).symm
          _ = (1 + D) ^ 15 * (1 + D) ^ 3 := by rw [hpow15]
          _ = (1 + D) ^ 18 := by ring
          _ = 1 := h18
      have h1D4 : (1 + D) ^ 4 = 1 + D := by
        calc (1 + D) ^ 4 = (1 + D) ^ 3 * (1 + D) := by ring
          _ = 1 * (1 + D) := by rw [hpow3]
          _ = 1 + D := one_mul _
      have hD4 : D ^ 4 = D := by
        linear_combination h1D4 - (2 * D + 3 * D ^ 2 + 2 * D ^ 3) * h2
      rw [hq_eq] at hb_eq_div hb_quad
      have hb_inv : b = D⁻¹ := by
        rw [hb_eq_div, sq, div_mul_eq_div_div, div_self hD, one_div]
      apply hb_quad
      rw [hb_inv, inv_pow]
      change (D ^ 4)⁻¹ = D⁻¹
      rw [hD4]

private lemma finrank_le_three_caseC (hm : Module.finrank F E = 4) (hchar : CharP E 2)
    {b : E} (hb_quad : b ^ (Nat.card F ^ 2) ≠ b)
    (hb_norm : 2 < Nat.card F → Algebra.norm F b ≠ 1)
    {W : Submodule E (Fin 4 → E)} (hW : Module.finrank E W = 2)
    (π : (Fin 4 → E) →ₗ[E] (E × E))
    (hπ : ∀ u : Fin 4 → E, π u = (u 0, u 1))
    (hmap : Module.finrank E (W.map π) = 2) :
    Module.finrank F ((W.restrictScalars F).comap (evasiveFourSpaceMap F E b)) ≤ 3 := by
  have hrange : LinearMap.range (π.domRestrict W) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hEq : LinearMap.range (π.domRestrict W) = W.map π := by
      ext x
      simp [Submodule.mem_map]
    rw [hEq, hmap, Module.finrank_prod, Module.finrank_self]
  have hsurj : Function.Surjective (π.domRestrict W) :=
    LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective (π.domRestrict W) := by
    have hdim : Module.finrank E W = Module.finrank E (E × E) := by
      rw [hW, Module.finrank_prod, Module.finrank_self]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let e : (E × E) ≃ₗ[E] W := (LinearEquiv.ofBijective (π.domRestrict W) ⟨hinj, hsurj⟩).symm
  let c1 : E := (e (1, 0) : Fin 4 → E) 2
  let c2 : E := (e (0, 1) : Fin 4 → E) 2
  let d1 : E := (e (1, 0) : Fin 4 → E) 3
  let d2 : E := (e (0, 1) : Fin 4 → E) 3
  have hW_eq : ∀ u ∈ W, u 2 = c1 * u 0 + c2 * u 1 ∧ u 3 = d1 * u 0 + d2 * u 1 := by
    intro u hu
    have he_u : e (u 0, u 1) = ⟨u, hu⟩ := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact (hπ u).symm
    have hpair : (u 0, u 1) = u 0 • ((1 : E), (0 : E)) + u 1 • ((0 : E), (1 : E)) := by
      ext <;> simp
    have hu_decomp : u = u 0 • (e (1, 0) : Fin 4 → E) + u 1 • (e (0, 1) : Fin 4 → E) := by
      have hval := congr_arg Subtype.val he_u
      rw [hpair, map_add, map_smul, map_smul] at hval
      simpa using hval.symm
    exact ⟨by simpa [c1, c2, mul_comm] using congr_fun hu_decomp 2,
      by simpa [d1, d2, mul_comm] using congr_fun hu_decomp 3⟩
  have hK1 : ∀ p ∈ (W.restrictScalars F).comap (evasiveFourSpaceMap F E b),
      p.1 ^ Nat.card F + p.2 ^ (Nat.card F ^ 3) = c1 * p.1 + c2 * p.2 := by
    intro p hp
    have h := (hW_eq (evasiveFourSpaceMap F E b p) hp).1
    rw [evasiveFourSpaceMap_apply] at h
    simpa using h
  have hK2 : ∀ p ∈ (W.restrictScalars F).comap (evasiveFourSpaceMap F E b),
      p.2 ^ Nat.card F + b * p.1 ^ (Nat.card F ^ 3) = d1 * p.1 + d2 * p.2 := by
    intro p hp
    have h := (hW_eq (evasiveFourSpaceMap F E b p) hp).2
    rw [evasiveFourSpaceMap_apply] at h
    simpa using h
  by_cases hD : 1 + c2 ^ Nat.card F * d2 = 0
  · exact finrank_le_three_caseC1 hm hchar hb_quad hb_norm hK1 hK2 hD
  · exact finrank_le_three_caseC2 hm hchar hb_quad hb_norm hK1 hK2 hD

end EvasiveProof

/-! ### Main Evasiveness and Existence Theorems -/

/-- In characteristic $2$, for a degree-$4$ finite field extension $E / F$ and any $b \in E$
with $b^{q^2} \neq b$ and (when $q > 2$) $N_{E/F}(b) \neq 1$, the $8$-dimensional $F$-subspace
`evasiveFourSpaceSubmodule F E b` is $(2, 3)$-evasive over $E$. -/
theorem isEvasive_two_three_evasiveFourSpaceSubmodule {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : Module.finrank F E = 4) (hchar : CharP E 2) {b : E}
    (hb_quad : b ^ Nat.card F ^ 2 ≠ b) (hb_norm : 2 < Nat.card F → Algebra.norm F b ≠ 1) :
    _root_.Projectivization.IsEvasive E 2 3 (evasiveFourSpaceSubmodule F E b) := by
  have _ : Finite F := finite_base F E
  have hb0 : b ≠ 0 := fun h ↦ hb_quad (by rw [h, zero_pow (pow_ne_zero 2 Nat.card_pos.ne')])
  rw [_root_.Projectivization.isEvasive_iff]
  refine ⟨span_evasiveFourSpaceSubmodule_eq_top hm hb0, fun W _ hW ↦ ⟨inferInstance, ?_⟩⟩
  let K : Submodule F (E × E) := (W.restrictScalars F).comap (evasiveFourSpaceMap F E b)
  have hmapK : K.map (evasiveFourSpaceMap F E b) =
      (W.restrictScalars F) ⊓ evasiveFourSpaceSubmodule F E b := by
    rw [evasiveFourSpaceSubmodule, Submodule.map_comap_eq, inf_comm]
  have hfinK : Module.finrank F ↥((W.restrictScalars F) ⊓ evasiveFourSpaceSubmodule F E b) =
      Module.finrank F K := by
    have hcomp : K.map (evasiveFourSpaceMap F E b) =
        LinearMap.range ((evasiveFourSpaceMap F E b).comp K.subtype) := by
      ext v
      simp [Submodule.mem_map]
    rw [← hmapK, hcomp]
    exact LinearMap.finrank_range_of_inj
      ((evasiveFourSpaceMap_injective b).comp Subtype.val_injective)
  rw [hfinK]
  let π : (Fin 4 → E) →ₗ[E] (E × E) :=
    LinearMap.prod (LinearMap.proj (0 : Fin 4)) (LinearMap.proj (1 : Fin 4))
  have hπ : ∀ u : Fin 4 → E, π u = (u 0, u 1) := fun _ ↦ rfl
  have hmap_le : Module.finrank E (W.map π) ≤ 2 := by
    rw [← hW]
    exact Submodule.finrank_map_le π W
  have hcases : Module.finrank E (W.map π) = 0 ∨ Module.finrank E (W.map π) = 1 ∨
      Module.finrank E (W.map π) = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hbot : W.map π = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hKbot : K = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro p hp
      have hmem : π (evasiveFourSpaceMap F E b p) ∈ W.map π := Submodule.mem_map_of_mem hp
      rw [hbot, Submodule.mem_bot, hπ, evasiveFourSpaceMap_apply] at hmem
      exact hmem
    rw [hKbot, finrank_bot]
    exact Nat.zero_le 3
  · exact finrank_le_three_caseB hm hchar hb_quad hW π hπ h1
  · exact finrank_le_three_caseC hm hchar hb_quad hb_norm hW π hπ h2

/-- Over every degree-$4$ extension $E / F$ of finite fields in characteristic $2$, there exists
an $8$-dimensional $(2, 3)$-evasive $F$-subspace $U \le E^4$. -/
theorem exists_isEvasive_two_three_finrank_eight_of_char_two (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : Module.finrank F E = 4) (hchar : CharP E 2) :
    ∃ U : Submodule F (Fin 4 → E),
      _root_.Projectivization.IsEvasive E 2 3 U ∧ Module.finrank F U = 8 := by
  have _ : Finite F := finite_base F E
  have hq_gt1 : 1 < Nat.card F := Finite.one_lt_card
  have hcardE : Nat.card E = Nat.card F ^ 4 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hm]
  by_cases hq2 : 2 < Nat.card F
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord : orderOf g = Nat.card F ^ 4 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardE]
    refine ⟨evasiveFourSpaceSubmodule F E (g : E),
      isEvasive_two_three_evasiveFourSpaceSubmodule hm hchar ?_ ?_,
      finrank_evasiveFourSpaceSubmodule hm (g : E)⟩
    · intro hquad
      have h1 : (g : E) ^ (Nat.card F ^ 2 - 1) = 1 := by
        have hmul : (g : E) ^ (Nat.card F ^ 2 - 1) * (g : E) = 1 * (g : E) := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 _ (by omega)), hquad, one_mul]
        exact mul_right_cancel₀ g.ne_zero hmul
      have hg1 : g ^ (Nat.card F ^ 2 - 1) = 1 := by ext; simpa using h1
      have hdvd : orderOf g ∣ Nat.card F ^ 2 - 1 := orderOf_dvd_of_pow_eq_one hg1
      have hpos : 0 < Nat.card F ^ 2 - 1 := by
        have : 1 < Nat.card F ^ 2 := one_lt_pow₀ hq_gt1 (by decide)
        omega
      have hle : orderOf g ≤ Nat.card F ^ 2 - 1 := Nat.le_of_dvd hpos hdvd
      rw [hord] at hle
      have hlt : Nat.card F ^ 2 < Nat.card F ^ 4 := Nat.pow_lt_pow_right hq_gt1 (by decide)
      omega
    · intro _ hnorm
      have hpow : (g : E) ^ (1 + Nat.card F + Nat.card F ^ 2 + Nat.card F ^ 3) = 1 := by
        have h := congr_arg (algebraMap F E) hnorm
        rw [map_one, algebraMap_norm_eq_mul_four (F := F) hm] at h
        simpa only [pow_add, pow_one] using h
      have hg1 : g ^ (1 + Nat.card F + Nat.card F ^ 2 + Nat.card F ^ 3) = 1 := by
        ext; simpa using hpow
      have hdvd : orderOf g ∣ 1 + Nat.card F + Nat.card F ^ 2 + Nat.card F ^ 3 :=
        orderOf_dvd_of_pow_eq_one hg1
      have hle : orderOf g ≤ 1 + Nat.card F + Nat.card F ^ 2 + Nat.card F ^ 3 :=
        Nat.le_of_dvd (by positivity) hdvd
      rw [hord] at hle
      set q := Nat.card F
      have hfac : q ^ 4 - 1 = (q - 1) * (1 + q + q ^ 2 + q ^ 3) := by
        zify [Nat.one_le_pow 4 q (by omega), (by omega : 1 ≤ q)]
        ring
      have h2le : 2 ≤ q - 1 := by omega
      have hpos_s : 0 < 1 + q + q ^ 2 + q ^ 3 := by positivity
      nlinarith
  · have hsub_card : Nat.card (IntermediateField.frobeniusPow F E 2) = Nat.card F ^ 2 :=
      IntermediateField.natCard_frobeniusPow_of_dvd (by rw [hm]; decide)
    have hlt : Nat.card (IntermediateField.frobeniusPow F E 2) < Nat.card E := by
      rw [hsub_card, hcardE]
      exact Nat.pow_lt_pow_right hq_gt1 (by decide)
    have hne_top : (IntermediateField.frobeniusPow F E 2 : Set E) ≠ Set.univ := by
      intro huniv
      have hcard_eq : Nat.card (IntermediateField.frobeniusPow F E 2) = Nat.card E :=
        Nat.card_congr (Equiv.ofBijective Subtype.val
          ⟨Subtype.val_injective, fun x ↦
            ⟨⟨x, show x ∈ (IntermediateField.frobeniusPow F E 2 : Set E) by rw [huniv]; trivial⟩,
              rfl⟩⟩)
      exact hlt.ne hcard_eq
    obtain ⟨b, hb_not_mem⟩ : ∃ b : E, b ∉ IntermediateField.frobeniusPow F E 2 := by
      by_contra hall
      push Not at hall
      exact hne_top (Set.eq_univ_of_forall hall)
    have hb_quad : b ^ Nat.card F ^ 2 ≠ b := by
      rwa [IntermediateField.mem_frobeniusPow] at hb_not_mem
    exact ⟨evasiveFourSpaceSubmodule F E b,
      isEvasive_two_three_evasiveFourSpaceSubmodule hm hchar hb_quad (fun h ↦ (hq2 h).elim),
      finrank_evasiveFourSpaceSubmodule hm b⟩

/-! ### Concrete Non-Vacuity Witness -/

example : ∃ U : Submodule (ZMod 2) (Fin 4 → GaloisField 2 4),
    _root_.Projectivization.IsEvasive (GaloisField 2 4) 2 3 U ∧
      Module.finrank (ZMod 2) U = 8 :=
  exists_isEvasive_two_three_finrank_eight_of_char_two (ZMod 2) (GaloisField 2 4)
    (GaloisField.finrank 2 (by decide : (4 : ℕ) ≠ 0)) inferInstance

end PaperLib.Projectivization
