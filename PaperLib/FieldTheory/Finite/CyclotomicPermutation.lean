module

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.FieldTheory.Finite.PowerWaring

import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Cyclotomic Index Permutation Criteria, Coset Monomials, and Binary Sums of Squares

This module develops cyclotomic-index criteria for univariate permutation polynomials over finite
fields, root-of-unity coset partitions and piecewise monomial bijectivity criteria, and the
Lidl--Niederreiter exact representation count for nonzero sums of two squares in odd
characteristic:

1. **Root-of-unity locus, quotient power fibers, and polynomial coprimality (`FiniteField`)**:
   for a finite field $F$ of cardinality $q = |F|$ and a divisor $d \mid (q - 1)$, the locus
   $\mu_d(F) = \{x \in F : x^d = 1\}$ excludes $0$, has cardinality $d$, and equals the image of
   $F^\times$ under $x \mapsto x^{(q - 1) / d}$ with uniform fibers of cardinality $(q - 1) / d$.
   A polynomial $g \in F[X]$ is divisible by $X^d - 1$ iff it vanishes on $\mu_d(F)$, and
   $h \in F[X]$ is coprime to $X^d - 1$ iff it vanishes nowhere on $\mu_d(F)$.
2. **Park--Lee--Wang--Zieve subgroup index permutation criterion (`FiniteField`)**:
   for $r > 0$, $d \mid (q - 1)$, and $h \in F[X]$, $X^r h(X^{(q - 1) / d})$ permutes $F$ iff
   $\gcd(r, (q - 1) / d) = 1$ and $x \mapsto x^r h(x)^{(q - 1) / d}$ permutes $\mu_d(F)$, with a
   sharpness counterexample at $r = 0$ over `ZMod 3` and explicit specialization to quadratic
   finite fields $|E| = q_0^2$ at $d = q_0 + 1$.
3. **Coset partition and piecewise monomial permutation criterion (`FiniteField.cosetOfUnity`)**:
   for $m \mid (|F| - 1)$, $d \mid m$, and a primitive $d$-th root of unity $\varepsilon \in F$,
   the cosets $A_k = \{x \in \mu_m(F) : x^{m / d} = \varepsilon^k\}$
   ($k \in \mathbb{Z} / d\mathbb{Z}$) satisfy $A_0 = \mu_{m / d}(F)$, have cardinality $m / d$, and
   partition $\mu_m(F)$ into pairwise disjoint cosets cut out by $X^{m / d} - \varepsilon^k$. A
   piecewise monomial map $g(x) = \lambda(k) x^{e(k)}$ on $A_k$ with $\lambda(k) \in A_{\pi(k)}$
   permutes $\mu_m(F)$ iff $\gcd(e(k), m / d) = 1$ for all $k$ and $k \mapsto \pi(k) + e(k) k$
   permutes $\mathbb{Z} / d\mathbb{Z}$.
4. **Binary sum-of-squares representation count (`FiniteField.twoPowRepCount_two_of_ne_zero`)**:
   over a finite field $F$ with $\mathrm{char}(F) \neq 2$, every nonzero $c \in F^\times$ has
   $|F| - 1$ representations $x^2 + y^2 = c$ when $|F| \equiv 1 \pmod{4}$ and $|F| + 1$ when
   $|F| \equiv 3 \pmod{4}$; in particular $q_0^2 - 1$ when $|E| = q_0^2$ with $q_0$ odd.

## Main declarations

- `FiniteField.pos_of_dvd_natCard_sub_one`, `FiniteField.zero_notMem_pow_eq_one`,
  `FiniteField.natCard_pow_eq_one_of_dvd`, `FiniteField.pow_card_sub_one_div_pow_eq_one`,
  `FiniteField.exists_pow_card_sub_one_div_eq`, `FiniteField.natCard_pow_card_sub_one_div_fiber`,
  `FiniteField.X_pow_sub_one_dvd_iff_forall_eval_eq_zero`,
  `FiniteField.isCoprime_X_pow_sub_one_iff`: root-of-unity locus cardinality, quotient-power
  fibers, and $(X^d - 1)$ divisibility/coprimality characterizations.
- `FiniteField.isPermutation_X_pow_mul_comp_X_pow_div_iff`,
  `FiniteField.isPermutation_zero_pow_counterexample_zmod_three`,
  `FiniteField.two_le_of_natCard_eq_sq`, `FiniteField.add_one_dvd_natCard_sub_one_of_natCard_eq_sq`,
  `FiniteField.natCard_sub_one_div_add_one_of_natCard_eq_sq`,
  `FiniteField.natCast_ne_zero_of_dvd_add_one_of_natCard_eq_sq`,
  `FiniteField.isPermutation_X_pow_mul_comp_X_pow_sub_one_iff`: the Park--Lee--Wang--Zieve
  subgroup index permutation criterion, $r = 0$ sharpness witness, and $|E| = q^2$ specialization.
- `FiniteField.cosetOfUnity`, `FiniteField.mem_cosetOfUnity_iff`,
  `FiniteField.mem_cosetOfUnity_natCast`, `FiniteField.mem_cosetOfUnity_intCast`,
  `FiniteField.cosetOfUnity_zero`, `FiniteField.natCard_cosetOfUnity`,
  `FiniteField.pairwiseDisjoint_cosetOfUnity`, `FiniteField.iUnion_cosetOfUnity`,
  `FiniteField.X_pow_sub_C_dvd_iff_forall_mem_cosetOfUnity`,
  `FiniteField.isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity`,
  `FiniteField.bijOn_of_coset_monomial_iff`: coset partition of $\mu_m(F)$ and piecewise monomial
  bijectivity criterion.
- `FiniteField.twoPowRepCount_two_of_ne_zero`, `FiniteField.twoPowRepCount_two_of_natCard_eq_sq`:
  Lidl--Niederreiter representation counts for nonzero binary sums of squares.

## References

* Xiang-dong Hou, Vincenzo Pallozzi Lavorante, *A General Construction of Permutation
  Polynomials of $\Bbb F_{q^2}$*, arXiv:2204.01545 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace FiniteField

/-!
### 1. Root-of-Unity Locus, Quotient Power Fibers, and Polynomial Coprimality
-/

section BinomialPolyHelpers

variable {F : Type*} [Field F]

private lemma isCoprime_X_sub_C_of_eval_ne_zero {h : F[X]} {x : F} (hne : h.eval x ≠ 0) :
    IsCoprime h (X - C x) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (by simp : IsRoot (h - C (h.eval x)) x)
  refine ⟨C (h.eval x)⁻¹, -C (h.eval x)⁻¹ * q, ?_⟩
  calc
    C (h.eval x)⁻¹ * h + -C (h.eval x)⁻¹ * q * (X - C x)
      = C (h.eval x)⁻¹ * C (h.eval x) := by linear_combination C (h.eval x)⁻¹ * hq
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hne, C_1]

private lemma X_pow_sub_C_dvd_iff_of_finset {n : ℕ} (hn : 0 < n) {a : F} {S : Finset F}
    (hcard : #S = n) (hroots : ∀ x ∈ S, x ^ n = a) {g : F[X]} :
    (X ^ n - C a : F[X]) ∣ g ↔ ∀ x ∈ S, g.eval x = 0 := by
  have hmonic : (X ^ n - C a : F[X]).Monic := monic_X_pow_sub_C a hn.ne'
  refine ⟨fun ⟨u, hu⟩ x hx ↦ by simp [hu, hroots x hx], fun heval ↦ ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hmonic]
  have hdeg : (g %ₘ (X ^ n - C a)).degree < #S := by
    rw [hcard, ← degree_X_pow_sub_C hn a]
    exact degree_modByMonic_lt g hmonic
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero S hdeg fun x hx ↦ ?_
  have hdiv := congrArg (eval x) (modByMonic_add_div g (X ^ n - C a))
  simpa [hroots x hx, heval x hx] using hdiv

private lemma X_pow_sub_C_eq_prod_of_finset {n : ℕ} (hn : 0 < n) {a : F} {S : Finset F}
    (hcard : #S = n) (hroots : ∀ x ∈ S, x ^ n = a) :
    (X ^ n - C a : F[X]) = ∏ x ∈ S, (X - C x) := by
  set P : F[X] := ∏ x ∈ S, (X - C x)
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x
  have hP_deg : P.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x]
    simp [hcard]
  have hdvd : (X ^ n - C a : F[X]) ∣ P := by
    rw [X_pow_sub_C_dvd_iff_of_finset hn hcard hroots]
    intro x hx
    rw [eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  rcases hdvd with ⟨q, hq⟩
  have hmonic_lhs : (X ^ n - C a : F[X]).Monic := monic_X_pow_sub_C a hn.ne'
  have hq0 : q ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by rw [hq, h0, mul_zero])
  have hdeg_eq : P.natDegree = (X ^ n - C a : F[X]).natDegree + q.natDegree := by
    rw [hq, natDegree_mul hmonic_lhs.ne_zero hq0]
  rw [hP_deg, natDegree_X_pow_sub_C] at hdeg_eq
  have hq_deg : q.natDegree = 0 := by omega
  have hq_lead : q.leadingCoeff = 1 := by
    have hl := congrArg leadingCoeff hq
    rw [hP_monic.leadingCoeff, leadingCoeff_mul, hmonic_lhs.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hq1 : q = 1 := by
    rw [eq_C_of_natDegree_eq_zero hq_deg]
    have hc0 : q.coeff 0 = 1 := by rw [← hq_deg, ← leadingCoeff, hq_lead]
    rw [hc0, C_1]
  rw [hq, hq1, mul_one]

private lemma isCoprime_X_pow_sub_C_iff_of_finset {n : ℕ} (hn : 0 < n) {a : F} {S : Finset F}
    (hcard : #S = n) (hroots : ∀ x ∈ S, x ^ n = a) {h : F[X]} :
    IsCoprime h (X ^ n - C a) ↔ ∀ x ∈ S, h.eval x ≠ 0 := by
  refine ⟨fun ⟨u, v, huv⟩ x hx h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hev := congrArg (eval x) huv
    simp [h0, hroots x hx] at hev
  · rw [X_pow_sub_C_eq_prod_of_finset hn hcard hroots]
    exact IsCoprime.prod_right fun x hx ↦ isCoprime_X_sub_C_of_eval_ne_zero (hne x hx)

end BinomialPolyHelpers

section RootsOfUnityLocus

variable {F : Type*} [Field F] [Finite F] {d : ℕ}

/-- Every divisor $d \mid (|F| - 1)$ over a finite field $F$ is strictly positive. -/
theorem pos_of_dvd_natCard_sub_one (hd : d ∣ Nat.card F - 1) : 0 < d := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.pos_of_dvd_of_pos hd (by omega)

/-- Zero never lies in the $d$-th root-of-unity locus $\{x \in F : x^d = 1\}$ when
$d \mid (|F| - 1)$. -/
theorem zero_notMem_pow_eq_one (hd : d ∣ Nat.card F - 1) :
    (0 : F) ∉ {x : F | x ^ d = 1} := by
  simp [zero_pow (pos_of_dvd_natCard_sub_one hd).ne']

/-- Over a finite field $F$, for any divisor $d \mid (|F| - 1)$, the $d$-th root-of-unity locus
$\{x \in F : x^d = 1\}$ has exact cardinality $d$. -/
theorem natCard_pow_eq_one_of_dvd (hd : d ∣ Nat.card F - 1) :
    Nat.card {x : F // x ^ d = 1} = d :=
  natCard_pow_fiber_of_exists (pos_of_dvd_natCard_sub_one hd) hd one_ne_zero ⟨1, one_pow d⟩

/-- For $d \mid (|F| - 1)$ and any nonzero $x \in F^\times$, $x^{(|F| - 1) / d}$ is a $d$-th root
of unity in $F$. -/
theorem pow_card_sub_one_div_pow_eq_one (hd : d ∣ Nat.card F - 1) {x : F} (hx : x ≠ 0) :
    (x ^ ((Nat.card F - 1) / d)) ^ d = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [← pow_mul, Nat.div_mul_cancel hd, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one x hx

/-- Every $d$-th root of unity $y \in \mu_d(F)$ ($d \mid |F| - 1$) is of the form
$x^{(|F| - 1) / d}$ for some nonzero $x \in F^\times$. -/
theorem exists_pow_card_sub_one_div_eq (hd : d ∣ Nat.card F - 1) {y : F} (hy : y ^ d = 1) :
    ∃ x : F, x ≠ 0 ∧ x ^ ((Nat.card F - 1) / d) = y := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  set s := (Nat.card F - 1) / d
  have hsd : s * d = Nat.card F - 1 := Nat.div_mul_cancel hd
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by rw [hs0, zero_mul] at hsd; omega
  have hs_dvd : s ∣ Nat.card F - 1 := ⟨d, hsd.symm⟩
  have hdiv_s : (Nat.card F - 1) / s = d := by rw [← hsd, Nat.mul_div_right d hs_pos]
  have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hd (h0 ▸ hy)
  obtain ⟨x, hx⟩ :=
    (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hs_dvd hy0).mpr
      (hdiv_s.symm ▸ hy)
  exact ⟨x, fun hx0 ↦ hy0 (by rw [← hx, hx0, zero_pow hs_pos.ne']), hx⟩

/-- For $d \mid (|F| - 1)$ and every $y \in \mu_d(F)$, the fiber
$\{x \in F^\times : x^{(|F| - 1) / d} = y\}$ has exact cardinality $(|F| - 1) / d$. -/
theorem natCard_pow_card_sub_one_div_fiber (hd : d ∣ Nat.card F - 1) {y : F} (hy : y ^ d = 1) :
    Nat.card {x : F // x ≠ 0 ∧ x ^ ((Nat.card F - 1) / d) = y} = (Nat.card F - 1) / d := by
  set s := (Nat.card F - 1) / d
  have hsd : s * d = Nat.card F - 1 := Nat.div_mul_cancel hd
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 ↦ by rw [hs0, zero_mul] at hsd; omega
  have hs_dvd : s ∣ Nat.card F - 1 := ⟨d, hsd.symm⟩
  have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hd (h0 ▸ hy)
  obtain ⟨x₀, _, hx₀⟩ := exists_pow_card_sub_one_div_eq hd hy
  have hequiv : {x : F // x ≠ 0 ∧ x ^ s = y} ≃ {x : F // x ^ s = y} :=
    { toFun := fun ⟨x, _, hxs⟩ ↦ ⟨x, hxs⟩
      invFun := fun ⟨x, hxs⟩ ↦
        ⟨x, fun hx0 ↦ hy0 (by rw [← hxs, hx0, zero_pow (by omega)]), hxs⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hequiv]
  exact natCard_pow_fiber_of_exists hs_pos hs_dvd hy0 ⟨x₀, hx₀⟩

/-- Over a finite field $F$, for $d \mid (|F| - 1)$ and $g \in F[X]$, $X^d - 1$ divides $g$ if
and only if $g(x) = 0$ for every $x \in F$ with $x^d = 1$. -/
theorem X_pow_sub_one_dvd_iff_forall_eval_eq_zero (hd : d ∣ Nat.card F - 1) {g : F[X]} :
    (X ^ d - 1 : F[X]) ∣ g ↔ ∀ x : F, x ^ d = 1 → g.eval x = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S : Finset F := univ.filter fun x : F ↦ x ^ d = 1
  have hcard : #S = d := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_pow_eq_one_of_dvd hd
  have h1 : (X ^ d - 1 : F[X]) = X ^ d - C 1 := by rw [C_1]
  rw [h1, X_pow_sub_C_dvd_iff_of_finset (pos_of_dvd_natCard_sub_one hd) hcard
    (fun x hx ↦ (mem_filter.mp hx).2)]
  simp [S]

/-- Over a finite field $F$, for $d \mid (|F| - 1)$ and $h \in F[X]$, $h$ is coprime to $X^d - 1$
in $F[X]$ if and only if $h(x) \neq 0$ for every $x \in F$ with $x^d = 1$. -/
theorem isCoprime_X_pow_sub_one_iff (hd : d ∣ Nat.card F - 1) {h : F[X]} :
    IsCoprime h (X ^ d - 1) ↔ ∀ x : F, x ^ d = 1 → h.eval x ≠ 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S : Finset F := univ.filter fun x : F ↦ x ^ d = 1
  have hcard : #S = d := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_pow_eq_one_of_dvd hd
  have h1 : (X ^ d - 1 : F[X]) = X ^ d - C 1 := by rw [C_1]
  rw [h1, isCoprime_X_pow_sub_C_iff_of_finset (pos_of_dvd_natCard_sub_one hd) hcard
    (fun x hx ↦ (mem_filter.mp hx).2)]
  simp [S]

end RootsOfUnityLocus

/-!
### 2. Park–Lee–Wang–Zieve Subgroup Index Permutation Criterion
-/

section ParkLeeWangZieve

private lemma bijOn_self_of_mapsTo_of_surjOn {α : Type*} [Finite α] {s : Set α} {f : α → α}
    (hmaps : Set.MapsTo f s s) (hsurj : Set.SurjOn f s s) :
    Set.BijOn f s s := by
  let g : s → s := fun x ↦ ⟨f x.val, hmaps x.property⟩
  have hg_surj : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, hxy⟩ := hsurj hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hg_bij : Function.Bijective g := Finite.surjective_iff_bijective.mp hg_surj
  refine ⟨hmaps, fun x₁ hx₁ x₂ hx₂ hfx ↦ ?_, hsurj⟩
  have hg_eq : g ⟨x₁, hx₁⟩ = g ⟨x₂, hx₂⟩ := Subtype.ext hfx
  exact congrArg Subtype.val (hg_bij.1 hg_eq)

private lemma bijOn_of_mapsTo_of_injOn_of_natCard_eq {α : Type*} [Finite α] {s t : Set α}
    {f : α → α} (hmaps : Set.MapsTo f s t) (hinj : Set.InjOn f s)
    (hcard : Nat.card s = Nat.card t) :
    Set.BijOn f s t := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  let _ : Fintype t := Fintype.ofFinite t
  have hcard_ft : Fintype.card s = Fintype.card t := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  let g : s → t := fun x ↦ ⟨f x.val, hmaps x.property⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦
    Subtype.ext (hinj x₁.property x₂.property (congrArg Subtype.val hgx))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_ft⟩
  refine ⟨hmaps, hinj, fun y hy ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hxy⟩ := hg_bij.2 ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hxy⟩

/-- **Park–Lee–Wang–Zieve subgroup index permutation criterion**: over a finite field $F$ of
cardinality $q = |F|$, for $r > 0$, $d \mid (q - 1)$, and $h \in F[X]$, the polynomial
$X^r h(X^{(q - 1) / d})$ permutes $F$ if and only if $\gcd(r, (q - 1) / d) = 1$ and
$x \mapsto x^r h(x)^{(q - 1) / d}$ permutes $\mu_d(F) = \{x \in F : x^d = 1\}$. -/
theorem isPermutation_X_pow_mul_comp_X_pow_div_iff {F : Type*} [Field F] [Finite F] {r d : ℕ}
    (hr : 0 < r) (hd : d ∣ Nat.card F - 1) (h : F[X]) :
    (X ^ r * h.comp (X ^ ((Nat.card F - 1) / d))).IsPermutation ↔
      Nat.Coprime r ((Nat.card F - 1) / d) ∧
        Set.BijOn (fun x : F ↦ x ^ r * (h.eval x) ^ ((Nat.card F - 1) / d))
          {x : F | x ^ d = 1} {x : F | x ^ d = 1} := by
  set s := (Nat.card F - 1) / d
  have hsd : s * d = Nat.card F - 1 := Nat.div_mul_cancel hd
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by rw [hs0, zero_mul] at hsd; omega
  have hs_dvd : s ∣ Nat.card F - 1 := ⟨d, hsd.symm⟩
  set f : F[X] := X ^ r * h.comp (X ^ s)
  set φ : F → F := fun x ↦ x ^ r * (h.eval x) ^ s
  have hf_eval (x : F) : f.eval x = x ^ r * h.eval (x ^ s) := by
    simp [f, eval_mul, eval_pow, eval_comp]
  have hf0 : f.eval 0 = 0 := by rw [hf_eval, zero_pow hr.ne', zero_mul]
  have hφ_pow (x : F) : (f.eval x) ^ s = φ (x ^ s) := by
    dsimp only [φ]
    rw [hf_eval, mul_pow, ← pow_mul, mul_comm r s, pow_mul]
  refine ⟨fun hf ↦ ?_, fun ⟨hcop, hbij⟩ ↦ ?_⟩
  · rw [Polynomial.isPermutation_iff] at hf
    have hf_ne0 {x : F} (hx : x ≠ 0) : f.eval x ≠ 0 := fun h0 ↦ hx (hf.1 (h0.trans hf0.symm))
    have hmaps : Set.MapsTo φ {x : F | x ^ d = 1} {x : F | x ^ d = 1} := fun y hy ↦ by
      obtain ⟨x, hx0, rfl⟩ := exists_pow_card_sub_one_div_eq hd hy
      rw [Set.mem_ofPred_eq, ← hφ_pow]
      exact pow_card_sub_one_div_pow_eq_one hd (hf_ne0 hx0)
    have hsurj : Set.SurjOn φ {x : F | x ^ d = 1} {x : F | x ^ d = 1} := fun z hz ↦ by
      obtain ⟨w, hw0, hwz⟩ := exists_pow_card_sub_one_div_eq hd hz
      obtain ⟨x, hfx⟩ := hf.2 w
      have hfx' : f.eval x = w := hfx
      have hx0 : x ≠ 0 := fun h0 ↦ hw0 (by rw [← hfx', h0, hf0])
      refine ⟨x ^ s, pow_card_sub_one_div_pow_eq_one hd hx0, ?_⟩
      rw [← hφ_pow, hfx', hwz]
    refine ⟨?_, bijOn_self_of_mapsTo_of_surjOn hmaps hsurj⟩
    obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hs_dvd
    set k := Nat.gcd r s
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right r hs_pos
    have hk_s : k ∣ s := Nat.gcd_dvd_right r s
    let u : F := ζ ^ (s / k)
    have hu_s : u ^ s = 1 := by
      dsimp only [u]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hu_r : u ^ r = 1 := by
      rcases Nat.gcd_dvd_left r s with ⟨qr, hqr⟩
      dsimp only [u]
      rw [hqr, ← pow_mul, ← mul_assoc, Nat.div_mul_cancel hk_s, pow_mul, hζ.pow_eq_one, one_pow]
    have hu1 : ζ ^ (s / k) = 1 :=
      hf.1 (by dsimp only; rw [hf_eval, hf_eval, hu_r, hu_s, one_pow, one_pow])
    have hs_dvd_div : s ∣ s / k := hζ.dvd_of_pow_eq_one (s / k) hu1
    have hsk_pos : 0 < s / k := Nat.div_pos (Nat.le_of_dvd hs_pos hk_s) hk_pos
    have hle : s ≤ s / k := Nat.le_of_dvd hsk_pos hs_dvd_div
    have hmul_eq : s / k * k = s := Nat.div_mul_cancel hk_s
    by_contra hk_ne1
    have hlt : s / k * 1 < s / k * k := Nat.mul_lt_mul_of_pos_left (by omega) hsk_pos
    omega
  · rw [Polynomial.isPermutation_iff_injective]
    have hf_nz {x : F} (hx : x ≠ 0) : f.eval x ≠ 0 ∧ h.eval (x ^ s) ≠ 0 := by
      have hxs : x ^ s ∈ {y : F | y ^ d = 1} := pow_card_sub_one_div_pow_eq_one hd hx
      have hφ_mem : (f.eval x) ^ s ∈ {y : F | y ^ d = 1} := hφ_pow x ▸ hbij.mapsTo hxs
      have hpow_ne0 : (f.eval x) ^ s ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hd (h0 ▸ hφ_mem)
      refine ⟨fun h0 ↦ hpow_ne0 (by rw [h0, zero_pow hs_pos.ne']), fun hh0 ↦ hpow_ne0 ?_⟩
      rw [hf_eval, hh0, mul_zero, zero_pow hs_pos.ne']
    intro x₁ x₂ hfeq
    have hfeq' : f.eval x₁ = f.eval x₂ := hfeq
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · rcases eq_or_ne x₂ 0 with rfl | hx₂
      · rfl
      · exact ((hf_nz hx₂).1 (hfeq'.symm.trans hf0)).elim
    · have hx₂ : x₂ ≠ 0 := fun h0 ↦ (hf_nz hx₁).1 (by rw [hfeq', h0, hf0])
      have hy₁ : x₁ ^ s ∈ {y : F | y ^ d = 1} := pow_card_sub_one_div_pow_eq_one hd hx₁
      have hy₂ : x₂ ^ s ∈ {y : F | y ^ d = 1} := pow_card_sub_one_div_pow_eq_one hd hx₂
      have hxs_eq : x₁ ^ s = x₂ ^ s := hbij.injOn hy₁ hy₂ (by rw [← hφ_pow, ← hφ_pow, hfeq'])
      have hxr_eq : x₁ ^ r = x₂ ^ r := by
        apply mul_right_cancel₀ (hf_nz hx₁).2
        have h2 := hf_eval x₂
        rw [← hxs_eq] at h2
        exact (hf_eval x₁).symm.trans (hfeq'.trans h2)
      let u : Fˣ := Units.mk0 x₁ hx₁ * (Units.mk0 x₂ hx₂)⁻¹
      have hu_r : u ^ r = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
          Units.val_mk0, mul_pow, inv_pow, hxr_eq, mul_inv_cancel₀ (pow_ne_zero r hx₂),
          Units.val_one]
      have hu_s : u ^ s = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
          Units.val_mk0, mul_pow, inv_pow, hxs_eq, mul_inv_cancel₀ (pow_ne_zero s hx₂),
          Units.val_one]
      have hord_one : orderOf u = 1 :=
        Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_r)
          (orderOf_dvd_of_pow_eq_one hu_s))
      have hval : x₁ * x₂⁻¹ = 1 := by
        simpa [u] using congrArg Units.val (orderOf_eq_one_iff.mp hord_one)
      exact mul_inv_eq_one₀ hx₂ |>.mp hval

/-- Hypothesis-sharpness witness at $r = 0$ over `ZMod 3` (with $d = 2$, so
$(|\mathrm{ZMod}\ 3| - 1) / 2 = 1$, and $h = X + 1$): the polynomial
$X^0 \cdot (X + 1)(X^1) = X + 1$ permutes `ZMod 3`, whereas
$x \mapsto x^0 (x + 1)^1$ does not map $\{x \in \mathrm{ZMod}\ 3 : x^2 = 1\}$ into itself (sending
$2 \mapsto 0$), showing that `0 < r` cannot be dropped in
`isPermutation_X_pow_mul_comp_X_pow_div_iff`. -/
theorem isPermutation_zero_pow_counterexample_zmod_three :
    ((X : (ZMod 3)[X]) ^ 0 *
        (X + 1 : (ZMod 3)[X]).comp (X ^ ((Nat.card (ZMod 3) - 1) / 2))).IsPermutation ∧
      ¬ Set.BijOn
          (fun x : ZMod 3 ↦
            x ^ 0 * ((X + 1 : (ZMod 3)[X]).eval x) ^ ((Nat.card (ZMod 3) - 1) / 2))
          {x : ZMod 3 | x ^ 2 = 1} {x : ZMod 3 | x ^ 2 = 1} := by
  have hcard : (Nat.card (ZMod 3) - 1) / 2 = 1 := by rw [Nat.card_zmod]
  rw [hcard]
  refine ⟨?_, fun hbij ↦ ?_⟩
  · have hpoly :
        (X : (ZMod 3)[X]) ^ 0 * (X + 1 : (ZMod 3)[X]).comp (X ^ 1) =
          C (1 : ZMod 3) * X + C (1 : ZMod 3) := by simp
    rw [hpoly]
    exact isUnit_one.isPermutation_C_mul_X_add_C (1 : ZMod 3)
  · have hmem2 : (2 : ZMod 3) ∈ {x : ZMod 3 | x ^ 2 = 1} := by decide
    have himg := hbij.mapsTo hmem2
    simp only [Set.mem_ofPred_eq, eval_add, eval_X, eval_one, pow_zero, pow_one, one_mul] at himg
    revert himg
    decide

end ParkLeeWangZieve

section QuadraticCardSpecialization

variable {E : Type*} [Field E] [Finite E] {q : ℕ}

/-- If a finite field $E$ has cardinality $|E| = q^2$, then $2 \le q$. -/
theorem two_le_of_natCard_eq_sq (hq : Nat.card E = q ^ 2) : 2 ≤ q := by
  have hgt : 1 < q ^ 2 := hq ▸ Finite.one_lt_card
  by_contra hlt
  interval_cases q <;> simp at hgt

/-- If a finite field $E$ has cardinality $|E| = q^2$, then $q + 1 \mid (|E| - 1)$. -/
theorem add_one_dvd_natCard_sub_one_of_natCard_eq_sq (hq : Nat.card E = q ^ 2) :
    q + 1 ∣ Nat.card E - 1 := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  refine ⟨q - 1, ?_⟩
  rw [hq]
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
  ring

/-- If a finite field $E$ has cardinality $|E| = q^2$, then $(|E| - 1) / (q + 1) = q - 1$. -/
theorem natCard_sub_one_div_add_one_of_natCard_eq_sq (hq : Nat.card E = q ^ 2) :
    (Nat.card E - 1) / (q + 1) = q - 1 := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hfac : Nat.card E - 1 = (q + 1) * (q - 1) := by
    rw [hq]
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.mul_div_right _ (Nat.succ_pos q)]

/-- If a finite field $E$ has cardinality $|E| = q^2$, then every divisor $d \mid (q + 1)$ casts to
a nonzero element $(d : E) \neq 0$. -/
theorem natCast_ne_zero_of_dvd_add_one_of_natCard_eq_sq (hq : Nat.card E = q ^ 2) {d : ℕ}
    (hd : d ∣ q + 1) : (d : E) ≠ 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  intro hd0
  set p := ringChar E
  obtain ⟨n, hp, hcard_p⟩ := FiniteField.card E p
  have hp_dvd_sq : p ∣ q ^ 2 := by
    rw [← hq, Nat.card_eq_fintype_card, hcard_p]
    exact dvd_pow_self p n.ne_zero
  have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hp_dvd_sq
  have hp_dvd_q1 : p ∣ q + 1 := dvd_trans ((ringChar.spec E d).mp hd0) hd
  exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd_q).mp hp_dvd_q1)

/-- Quadratic-cardinality specialization of `isPermutation_X_pow_mul_comp_X_pow_div_iff`: when
$|E| = q^2$ and $r > 0$, $X^r h(X^{q - 1})$ permutes $E$ if and only if $\gcd(r, q - 1) = 1$ and
$x \mapsto x^r h(x)^{q - 1}$ permutes $\mu_{q + 1}(E) = \{x \in E : x^{q + 1} = 1\}$. -/
theorem isPermutation_X_pow_mul_comp_X_pow_sub_one_iff (hq : Nat.card E = q ^ 2) {r : ℕ}
    (hr : 0 < r) (h : E[X]) :
    (X ^ r * h.comp (X ^ (q - 1))).IsPermutation ↔
      Nat.Coprime r (q - 1) ∧
        Set.BijOn (fun x : E ↦ x ^ r * (h.eval x) ^ (q - 1))
          {x : E | x ^ (q + 1) = 1} {x : E | x ^ (q + 1) = 1} := by
  have hdvd := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hdiv := natCard_sub_one_div_add_one_of_natCard_eq_sq hq
  simpa only [hdiv] using isPermutation_X_pow_mul_comp_X_pow_div_iff hr hdvd h

end QuadraticCardSpecialization

/-!
### 3. Coset Partition and Piecewise Monomial Permutation Criterion
-/

section CosetOfUnityDefs

variable {F : Type*} [Field F]

/-- Given a field $F$, natural numbers $m, d$, an element $\varepsilon \in F$, and an index
$k \in \mathbb{Z} / d\mathbb{Z}$, `FiniteField.cosetOfUnity m d ε k` is the subset
$\{x \in F : x^m = 1 \text{ and } x^{m / d} = \varepsilon^{k.\mathrm{val}}\}$. -/
def cosetOfUnity (m d : ℕ) (ε : F) (k : ZMod d) : Set F :=
  {x : F | x ^ m = 1 ∧ x ^ (m / d) = ε ^ k.val}

/-- Definitional unfolding of `FiniteField.cosetOfUnity`. -/
theorem cosetOfUnity_def (m d : ℕ) (ε : F) (k : ZMod d) :
    cosetOfUnity m d ε k = {x : F | x ^ m = 1 ∧ x ^ (m / d) = ε ^ k.val} :=
  rfl

/-- Membership characterization for `FiniteField.cosetOfUnity`. -/
@[simp, grind =]
theorem mem_cosetOfUnity_iff {m d : ℕ} {ε : F} {k : ZMod d} {x : F} :
    x ∈ cosetOfUnity m d ε k ↔ x ^ m = 1 ∧ x ^ (m / d) = ε ^ k.val :=
  Iff.rfl

private lemma mem_cosetOfUnity_iff_pow_div_eq {m d : ℕ} (hd : d ∣ m) {ε : F}
    (hε : IsPrimitiveRoot ε d) (k : ZMod d) {x : F} :
    x ∈ cosetOfUnity m d ε k ↔ x ^ (m / d) = ε ^ k.val := by
  rw [mem_cosetOfUnity_iff, and_iff_right_iff_imp]
  intro hx
  rw [← Nat.div_mul_cancel hd, pow_mul, hx, ← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]

/-- When `ε` is a primitive `d`-th root of unity, membership in `cosetOfUnity m d ε (k : ZMod d)`
for `k : ℕ` replaces `ε ^ (k : ZMod d).val` by `ε ^ k`. -/
theorem mem_cosetOfUnity_natCast {m d : ℕ} {ε : F} (hε : IsPrimitiveRoot ε d) (k : ℕ) {x : F} :
    x ∈ cosetOfUnity m d ε (k : ZMod d) ↔ x ^ m = 1 ∧ x ^ (m / d) = ε ^ k := by
  rw [mem_cosetOfUnity_iff]
  rcases eq_or_ne d 0 with rfl | hd0
  · rfl
  · have : NeZero d := ⟨hd0⟩
    have hpow : ε ^ (k : ZMod d).val = ε ^ k := by
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul, hε.pow_eq_one, one_pow, mul_one]
    rw [hpow]

/-- At `k = 0` with `d ∣ m`, `cosetOfUnity m d ε 0` coincides with the `(m / d)`-th root-of-unity
locus `{x : F | x ^ (m / d) = 1}`. -/
theorem cosetOfUnity_zero {m d : ℕ} (hd : d ∣ m) (ε : F) :
    cosetOfUnity m d ε 0 = {x : F | x ^ (m / d) = 1} := by
  ext x
  rw [mem_cosetOfUnity_iff, ZMod.val_zero, pow_zero, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hx
  rw [← Nat.div_mul_cancel hd, pow_mul, hx, one_pow]

/-- When `ε` is a primitive `d`-th root of unity, the sets `cosetOfUnity m d ε k` indexed by
`k : ZMod d` are pairwise disjoint. -/
theorem pairwiseDisjoint_cosetOfUnity (m : ℕ) {d : ℕ} {ε : F} (hε : IsPrimitiveRoot ε d) :
    (Set.univ : Set (ZMod d)).PairwiseDisjoint (cosetOfUnity m d ε) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [mem_cosetOfUnity_iff] at hx₁ hx₂
  rcases eq_or_ne d 0 with rfl | hd0
  · have hv1 : ZMod.val k₁ = 0 :=
      Nat.eq_zero_of_zero_dvd (hε.dvd_of_pow_eq_one _ (by simpa using hx₁.2.symm))
    have hv2 : ZMod.val k₂ = 0 :=
      Nat.eq_zero_of_zero_dvd (hε.dvd_of_pow_eq_one _ (by simpa using hx₂.2.symm))
    exact (Int.natAbs_eq_zero.mp hv1).trans (Int.natAbs_eq_zero.mp hv2).symm
  · have : NeZero d := ⟨hd0⟩
    exact ZMod.val_injective d
      (hε.pow_inj (ZMod.val_lt k₁) (ZMod.val_lt k₂) (hx₁.2.symm.trans hx₂.2))

/-- When `d ∣ m` and `ε` is a primitive `d`-th root of unity, the cosets `cosetOfUnity m d ε k`
cover `{x : F | x ^ m = 1}`. -/
theorem iUnion_cosetOfUnity {m d : ℕ} (hd : d ∣ m) {ε : F} (hε : IsPrimitiveRoot ε d) :
    (⋃ k : ZMod d, cosetOfUnity m d ε k) = {x : F | x ^ m = 1} := by
  ext x
  simp only [Set.mem_iUnion, mem_cosetOfUnity_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hxm, _⟩ ↦ hxm, fun hxm ↦ ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · obtain rfl : m = 0 := Nat.eq_zero_of_zero_dvd hd
    exact ⟨0, pow_zero x, by simp⟩
  · classical
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have : NeZero d := ⟨hd0⟩
    set y := x ^ (m / d)
    have hyd : y ^ d = 1 := by
      dsimp only [y]; rw [← pow_mul, Nat.div_mul_cancel hd, hxm]
    let S : Finset F := (range d).image fun j : ℕ ↦ ε ^ j
    have hS_card : #S = d := by
      rw [card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h ↦
        hε.pow_inj (mem_range.mp hj₁) (mem_range.mp hj₂) h), card_range]
    have hS_roots : ∀ z ∈ S, z ^ d = 1 := fun z hz ↦ by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
    have hprod := congrArg (eval y) (X_pow_sub_C_eq_prod_of_finset hd_pos hS_card hS_roots)
    simp only [eval_sub, eval_pow, eval_X, eval_C, hyd, sub_self, eval_prod] at hprod
    obtain ⟨z, hzS, hyz⟩ := Finset.prod_eq_zero_iff.mp hprod.symm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hzS
    have hy_eq : y = ε ^ j := sub_eq_zero.mp (by simpa using hyz)
    exact ⟨(j : ZMod d), hxm, by rw [ZMod.val_natCast_of_lt (mem_range.mp hj), ← hy_eq]⟩

end CosetOfUnityDefs

section CosetOfUnityFinite

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F`, when `ε` is a primitive `d`-th root of unity and `k : ℤ`, membership
in `cosetOfUnity m d ε (k : ZMod d)` replaces `ε ^ (k : ZMod d).val` by the integer power `ε ^ k`.
-/
theorem mem_cosetOfUnity_intCast {m d : ℕ} {ε : F} (hε : IsPrimitiveRoot ε d) (k : ℤ) {x : F} :
    x ∈ cosetOfUnity m d ε (k : ZMod d) ↔ x ^ m = 1 ∧ x ^ (m / d) = ε ^ k := by
  rw [mem_cosetOfUnity_iff]
  rcases eq_or_ne d 0 with rfl | hd0
  · have hε0 : ε = 0 := by
      by_contra hne0
      let _ : Fintype F := Fintype.ofFinite F
      have hpow1 : ε ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one ε hne0
      have h0dvd := Nat.eq_zero_of_zero_dvd (hε.dvd_of_pow_eq_one (Nat.card F - 1) hpow1)
      have hq : 1 < Nat.card F := Finite.one_lt_card
      omega
    subst hε0
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · let k0 : ZMod 0 := k
      have hv_ne : k0.val ≠ 0 := Int.natAbs_ne_zero.mpr hk0
      change x ^ m = 1 ∧ x ^ (m / 0) = (0 : F) ^ k0.val ↔ _
      rw [zero_pow hv_ne, zero_zpow k hk0]
  · have : NeZero d := ⟨hd0⟩
    have hε_ne : ε ≠ 0 := hε.ne_zero hd0
    have hpow : ε ^ (k : ZMod d).val = ε ^ k := by
      rw [← zpow_natCast, ZMod.val_intCast]
      conv_rhs => rw [← Int.emod_add_mul_ediv k d, zpow_add₀ hε_ne, zpow_mul, zpow_natCast,
        hε.pow_eq_one, one_zpow, mul_one]
    rw [hpow]

/-- Over a finite field `F`, if `m ∣ |F| - 1`, `d ∣ m`, and `IsPrimitiveRoot ε d`, then every coset
`cosetOfUnity m d ε k` (`k : ZMod d`) has exact cardinality `m / d`. -/
theorem natCard_cosetOfUnity {m d : ℕ} (hm : m ∣ Nat.card F - 1) (hd : d ∣ m) {ε : F}
    (hε : IsPrimitiveRoot ε d) (k : ZMod d) :
    Nat.card (cosetOfUnity m d ε k) = m / d := by
  have hm_pos : 0 < m := pos_of_dvd_natCard_sub_one hm
  have hd_pos : 0 < d := pos_of_dvd_natCard_sub_one (dvd_trans hd hm)
  set s := m / d
  have hsd : s * d = m := Nat.div_mul_cancel hd
  have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hd_pos
  have hs_dvd : s ∣ Nat.card F - 1 := dvd_trans ⟨d, hsd.symm⟩ hm
  have hεk_ne : ε ^ k.val ≠ 0 := pow_ne_zero k.val (hε.ne_zero hd_pos.ne')
  have hex : ∃ x : F, x ^ s = ε ^ k.val := by
    rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hs_dvd hεk_ne]
    rcases hm with ⟨t, ht⟩
    have hdiv_eq : (Nat.card F - 1) / s = d * t := by
      rw [ht, ← hsd, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < s)]
    rw [hdiv_eq, ← pow_mul, ← mul_assoc, mul_comm k.val d, mul_assoc, pow_mul, hε.pow_eq_one,
      one_pow]
  have hequiv : cosetOfUnity m d ε k ≃ {x : F // x ^ s = ε ^ k.val} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (mem_cosetOfUnity_iff_pow_div_eq hd hε k).mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (mem_cosetOfUnity_iff_pow_div_eq hd hε k).mpr hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hequiv]
  exact natCard_pow_fiber_of_exists hs_pos hs_dvd hεk_ne hex

/-- Over a finite field `F` with `m ∣ |F| - 1`, `d ∣ m`, and `IsPrimitiveRoot ε d`, a polynomial
`g : F[X]` is divisible by `X ^ (m / d) - C (ε ^ k.val)` if and only if `g` vanishes on
`cosetOfUnity m d ε k`. -/
theorem X_pow_sub_C_dvd_iff_forall_mem_cosetOfUnity {m d : ℕ} (hm : m ∣ Nat.card F - 1)
    (hd : d ∣ m) {ε : F} (hε : IsPrimitiveRoot ε d) (k : ZMod d) {g : F[X]} :
    (X ^ (m / d) - C (ε ^ k.val)) ∣ g ↔ ∀ x ∈ cosetOfUnity m d ε k, g.eval x = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hm_pos : 0 < m := pos_of_dvd_natCard_sub_one hm
  have hd_pos : 0 < d := pos_of_dvd_natCard_sub_one (dvd_trans hd hm)
  have hs_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hd_pos
  let S : Finset F := univ.filter fun x : F ↦ x ∈ cosetOfUnity m d ε k
  have hcard : #S = m / d := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_cosetOfUnity hm hd hε k
  rw [X_pow_sub_C_dvd_iff_of_finset hs_pos hcard fun x hx ↦ ((mem_filter.mp hx).2).2]
  simp [S]

/-- Over a finite field `F` with `m ∣ |F| - 1`, `d ∣ m`, and `IsPrimitiveRoot ε d`, a polynomial
`h : F[X]` is coprime to `X ^ (m / d) - C (ε ^ k.val)` if and only if `h` vanishes nowhere on
`cosetOfUnity m d ε k`. -/
theorem isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity {m d : ℕ} (hm : m ∣ Nat.card F - 1)
    (hd : d ∣ m) {ε : F} (hε : IsPrimitiveRoot ε d) (k : ZMod d) {h : F[X]} :
    IsCoprime h (X ^ (m / d) - C (ε ^ k.val)) ↔ ∀ x ∈ cosetOfUnity m d ε k, h.eval x ≠ 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hm_pos : 0 < m := pos_of_dvd_natCard_sub_one hm
  have hd_pos : 0 < d := pos_of_dvd_natCard_sub_one (dvd_trans hd hm)
  have hs_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hd_pos
  let S : Finset F := univ.filter fun x : F ↦ x ∈ cosetOfUnity m d ε k
  have hcard : #S = m / d := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_cosetOfUnity hm hd hε k
  rw [isCoprime_X_pow_sub_C_iff_of_finset hs_pos hcard fun x hx ↦ ((mem_filter.mp hx).2).2]
  simp [S]

private lemma injOn_zpow_pow_eq_one_iff_gcd_eq_one {s : ℕ} (hs : s ∣ Nat.card F - 1) (n : ℤ) :
    Set.InjOn (fun u : F ↦ u ^ n) {u : F | u ^ s = 1} ↔ Int.gcd n s = 1 := by
  have hs_pos : 0 < s := pos_of_dvd_natCard_sub_one hs
  refine ⟨fun hinj ↦ ?_, fun hcop u₁ hu₁ u₂ hu₂ hpow ↦ ?_⟩
  · obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hs
    set g := Int.gcd n s
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right n (by omega)
    have hg_dvd_s : g ∣ s := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n s)
    let u : F := ζ ^ (s / g)
    have hu_mem : u ∈ {x : F | x ^ s = 1} := by
      dsimp only [u]; rw [Set.mem_ofPred_eq, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hu_n : u ^ n = (1 : F) ^ n := by
      rcases Int.gcd_dvd_left n s with ⟨q, hq⟩
      dsimp only [u]
      rw [hq, zpow_mul, zpow_natCast, ← pow_mul, Nat.div_mul_cancel hg_dvd_s, hζ.pow_eq_one,
        one_zpow, one_zpow]
    have hu1 : ζ ^ (s / g) = 1 := hinj hu_mem (by simp) hu_n
    have hs_dvd_div : s ∣ s / g := hζ.dvd_of_pow_eq_one (s / g) hu1
    have hsg_pos : 0 < s / g := Nat.div_pos (Nat.le_of_dvd hs_pos hg_dvd_s) hg_pos
    have hle : s ≤ s / g := Nat.le_of_dvd hsg_pos hs_dvd_div
    have hmul_eq : s / g * g = s := Nat.div_mul_cancel hg_dvd_s
    by_contra hg_ne1
    have hlt : s / g * 1 < s / g * g := Nat.mul_lt_mul_of_pos_left (by omega) hsg_pos
    omega
  · dsimp only at hpow
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hs (h0 ▸ hu₁)
    have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hs (h0 ▸ hu₂)
    let w : Fˣ := Units.mk0 u₁ hu₁_ne * (Units.mk0 u₂ hu₂_ne)⁻¹
    have hw_n : w ^ n = 1 := by
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        Units.val_mk0, mul_zpow, inv_zpow, hpow, mul_inv_cancel₀ (zpow_ne_zero n hu₂_ne),
        Units.val_one]
    have hw_s : w ^ (s : ℤ) = 1 := by
      rw [zpow_natCast]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        Units.val_mk0, mul_pow, inv_pow, hu₁, hu₂, inv_one, mul_one, Units.val_one]
    have hbez := Int.gcd_eq_gcd_ab n s
    rw [hcop, Nat.cast_one] at hbez
    have hw1 : w = 1 := by
      calc
        w = w ^ (1 : ℤ) := (zpow_one w).symm
        _ = w ^ (n * Int.gcdA n s + (s : ℤ) * Int.gcdB n s) := by rw [← hbez]
        _ = (w ^ n) ^ Int.gcdA n s * (w ^ (s : ℤ)) ^ Int.gcdB n s := by
          rw [zpow_add, zpow_mul, zpow_mul]
        _ = 1 := by rw [hw_n, hw_s, one_zpow, one_zpow, mul_one]
    have hval : u₁ * u₂⁻¹ = 1 := by simpa [w] using congrArg Units.val hw1
    exact mul_inv_eq_one₀ hu₂_ne |>.mp hval

/-- **Piecewise monomial permutation criterion on $\mu_m(F)$**: let $m \mid (|F| - 1)$, $d \mid m$,
and let $\varepsilon \in F$ be a primitive $d$-th root of unity. Suppose $\lambda(k) \in A_{\pi(k)}$
for all $k \in \mathbb{Z} / d\mathbb{Z}$ and $g(x) = \lambda(k) x^{e(k)}$ on each coset
$A_k = \mathrm{cosetOfUnity}\ m\ d\ \varepsilon\ k$. Then $g$ permutes $\{x \in F : x^m = 1\}$ if
and only if $\gcd(e(k), m / d) = 1$ for every $k \in \mathbb{Z} / d\mathbb{Z}$ and
$k \mapsto \pi(k) + e(k) k$ is a bijection of $\mathbb{Z} / d\mathbb{Z}$. -/
theorem bijOn_of_coset_monomial_iff {m d : ℕ} (hm : m ∣ Nat.card F - 1) (hd : d ∣ m) {ε : F}
    (hε : IsPrimitiveRoot ε d) {e : ZMod d → ℤ} {π : ZMod d → ZMod d} {lam : ZMod d → F}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity m d ε (π k)) {g : F → F}
    (hg : ∀ k : ZMod d, ∀ x ∈ cosetOfUnity m d ε k, g x = lam k * x ^ (e k)) :
    Set.BijOn g {x : F | x ^ m = 1} {x : F | x ^ m = 1} ↔
      (∀ k : ZMod d, Int.gcd (e k) (m / d) = 1) ∧
        Function.Bijective (fun k : ZMod d ↦ π k + (e k : ZMod d) * k) := by
  have hm_pos : 0 < m := pos_of_dvd_natCard_sub_one hm
  have hd_pos : 0 < d := pos_of_dvd_natCard_sub_one (dvd_trans hd hm)
  have : NeZero d := ⟨hd_pos.ne'⟩
  set s := m / d
  have hsd : s * d = m := Nat.div_mul_cancel hd
  have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hd_pos
  have hs_dvd : s ∣ Nat.card F - 1 := dvd_trans ⟨d, hsd.symm⟩ hm
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  set τ : ZMod d → ZMod d := fun k ↦ π k + (e k : ZMod d) * k
  have hmaps_coset (k : ZMod d) :
      Set.MapsTo g (cosetOfUnity m d ε k) (cosetOfUnity m d ε (τ k)) := fun x hx ↦ by
    have hlam_k := hlam k
    let z : ℤ := ((π k).val : ℤ) + e k * (k.val : ℤ)
    have hz_cast : (z : ZMod d) = τ k := by
      dsimp only [z, τ]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← hz_cast, mem_cosetOfUnity_intCast hε z, hg k x hx]
    refine ⟨?_, ?_⟩
    · rw [mul_pow, hlam_k.1, one_mul, ← zpow_natCast (x ^ e k) m, ← zpow_mul, mul_comm (e k),
        zpow_mul, zpow_natCast, hx.1, one_zpow]
    · rw [mul_pow, hlam_k.2, ← zpow_natCast (x ^ e k) s, ← zpow_mul, mul_comm (e k), zpow_mul,
        zpow_natCast, hx.2]
      dsimp only [z]
      rw [zpow_add₀ hε_ne, zpow_natCast, mul_comm (e k), zpow_mul, zpow_natCast]
  have hmaps_all : Set.MapsTo g {x : F | x ^ m = 1} {x : F | x ^ m = 1} := by
    rw [← iUnion_cosetOfUnity hd hε]
    rintro x ⟨_, ⟨k, rfl⟩, hxk⟩
    exact Set.mem_iUnion.mpr ⟨τ k, hmaps_coset k hxk⟩
  have hcoset_nonempty (k : ZMod d) : (cosetOfUnity m d ε k).Nonempty := by
    have hpos : 0 < Nat.card (cosetOfUnity m d ε k) := by
      rw [natCard_cosetOfUnity hm hd hε k]; exact hs_pos
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨x, hx⟩
  have hinj_coset_iff (k : ZMod d) :
      Set.InjOn g (cosetOfUnity m d ε k) ↔ Int.gcd (e k) s = 1 := by
    obtain ⟨x₀, hx₀⟩ := hcoset_nonempty k
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hm (h0 ▸ hx₀.1)
    have hlam_ne : lam k ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hm (h0 ▸ (hlam k).1)
    have hc_ne : lam k * x₀ ^ (e k) ≠ 0 := mul_ne_zero hlam_ne (zpow_ne_zero (e k) hx₀_ne)
    rw [← injOn_zpow_pow_eq_one_iff_gcd_eq_one hs_dvd (e k)]
    refine ⟨fun hinj u₁ hu₁ u₂ hu₂ hpow ↦ ?_, fun hinj x₁ hx₁ x₂ hx₂ hgx ↦ ?_⟩
    · dsimp only at hpow
      have hmul_mem {u : F} (hu : u ∈ {v : F | v ^ s = 1}) :
          x₀ * u ∈ cosetOfUnity m d ε k := by
        rw [mem_cosetOfUnity_iff_pow_div_eq hd hε k, mul_pow, hx₀.2, hu, mul_one]
      have hg_eq : g (x₀ * u₁) = g (x₀ * u₂) := by
        rw [hg k _ (hmul_mem hu₁), hg k _ (hmul_mem hu₂), mul_zpow, mul_zpow, hpow]
      exact mul_left_cancel₀ hx₀_ne (hinj (hmul_mem hu₁) (hmul_mem hu₂) hg_eq)
    · let u₁ : F := x₀⁻¹ * x₁
      let u₂ : F := x₀⁻¹ * x₂
      have hu₁ : u₁ ∈ {v : F | v ^ s = 1} := by
        dsimp only [u₁]
        rw [Set.mem_ofPred_eq, mul_pow, inv_pow, hx₀.2, hx₁.2,
          inv_mul_cancel₀ (pow_ne_zero k.val hε_ne)]
      have hu₂ : u₂ ∈ {v : F | v ^ s = 1} := by
        dsimp only [u₂]
        rw [Set.mem_ofPred_eq, mul_pow, inv_pow, hx₀.2, hx₂.2,
          inv_mul_cancel₀ (pow_ne_zero k.val hε_ne)]
      have hx₁_eq : x₁ = x₀ * u₁ := by dsimp only [u₁]; rw [mul_inv_cancel_left₀ hx₀_ne]
      have hx₂_eq : x₂ = x₀ * u₂ := by dsimp only [u₂]; rw [mul_inv_cancel_left₀ hx₀_ne]
      have hpow_eq : u₁ ^ (e k) = u₂ ^ (e k) := by
        apply mul_left_cancel₀ hc_ne
        calc
          lam k * x₀ ^ (e k) * u₁ ^ (e k)
            = g (x₀ * u₁) := by rw [hg k _ (hx₁_eq ▸ hx₁), mul_zpow x₀ u₁, mul_assoc]
          _ = g (x₀ * u₂) := by rw [← hx₁_eq, ← hx₂_eq, hgx]
          _ = lam k * x₀ ^ (e k) * u₂ ^ (e k) := by
            rw [hg k _ (hx₂_eq ▸ hx₂), mul_zpow x₀ u₂, mul_assoc]
      rw [hx₁_eq, hx₂_eq, hinj hu₁ hu₂ hpow_eq]
  refine ⟨fun hbij ↦ ?_, fun ⟨hgcd, hτ_bij⟩ ↦ ?_⟩
  · have hgcd : ∀ k : ZMod d, Int.gcd (e k) s = 1 := fun k ↦
      (hinj_coset_iff k).mp (hbij.injOn.mono fun x hx ↦ hx.1)
    refine ⟨hgcd, Finite.injective_iff_bijective.mp fun k₁ k₂ hτ_eq ↦ ?_⟩
    obtain ⟨x₁, hx₁⟩ := hcoset_nonempty k₁
    have hbij_k₂ : Set.BijOn g (cosetOfUnity m d ε k₂) (cosetOfUnity m d ε (τ k₂)) :=
      bijOn_of_mapsTo_of_injOn_of_natCard_eq (hmaps_coset k₂)
        ((hinj_coset_iff k₂).mpr (hgcd k₂))
        (by rw [natCard_cosetOfUnity hm hd hε k₂, natCard_cosetOfUnity hm hd hε (τ k₂)])
    obtain ⟨x₂, hx₂, hgx₂⟩ := hbij_k₂.surjOn (hτ_eq ▸ hmaps_coset k₁ hx₁)
    have hx_eq : x₁ = x₂ := hbij.injOn hx₁.1 hx₂.1 hgx₂.symm
    by_contra hkne
    exact Set.disjoint_left.mp (pairwiseDisjoint_cosetOfUnity m hε trivial trivial hkne) hx₁
      (hx_eq ▸ hx₂)
  · have hinj_all : Set.InjOn g {x : F | x ^ m = 1} := fun x₁ hx₁ x₂ hx₂ hgx ↦ by
      rw [← iUnion_cosetOfUnity hd hε, Set.mem_iUnion] at hx₁ hx₂
      obtain ⟨k₁, hx₁k⟩ := hx₁
      obtain ⟨k₂, hx₂k⟩ := hx₂
      have hg₁ : g x₁ ∈ cosetOfUnity m d ε (τ k₁) := hmaps_coset k₁ hx₁k
      have hg₂ : g x₁ ∈ cosetOfUnity m d ε (τ k₂) := hgx ▸ hmaps_coset k₂ hx₂k
      have hτ_eq : τ k₁ = τ k₂ := by
        by_contra hτ_ne
        exact Set.disjoint_left.mp (pairwiseDisjoint_cosetOfUnity m hε trivial trivial hτ_ne)
          hg₁ hg₂
      exact (hinj_coset_iff k₁).mpr (hgcd k₁) hx₁k (hτ_bij.1 hτ_eq ▸ hx₂k) hgx
    exact bijOn_of_mapsTo_of_injOn_of_natCard_eq hmaps_all hinj_all rfl

end CosetOfUnityFinite

/-!
### 4. Lidl–Niederreiter Binary Sum-of-Squares Representation Count
-/

section SumOfTwoSquares

/-- **Lidl–Niederreiter binary sum-of-squares count**: over a finite field $F$ with
$\mathrm{char}(F) \neq 2$ and for every nonzero $c \in F^\times$, the number of ordered pairs
$(x, y) \in F^2$ satisfying $x^2 + y^2 = c$ equals $|F| - 1$ if $|F| \equiv 1 \pmod{4}$ and
$|F| + 1$ otherwise ($|F| \equiv 3 \pmod{4}$). -/
theorem twoPowRepCount_two_of_ne_zero {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {c : F} (hc : c ≠ 0) :
    twoPowRepCount F 2 c = if Nat.card F % 4 = 1 then Nat.card F - 1 else Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq_gt1 : 1 < Nat.card F := Finite.one_lt_card
  have hodd : Nat.card F % 2 = 1 := by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.odd_card_of_char_ne_two hchar
  have hdvd2 : 2 ∣ Nat.card F - 1 := by omega
  have he : 1 ≤ 2 := by decide
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  set χ := orderPowChar he hdvd2 hg
  have hexp := twoPowRepCount_eq_card_add_sum_jacobiSum he hdvd2 hg hc
  rw [Nat.Ico_succ_singleton 1, sum_singleton, sum_singleton, show 1 + 1 = 2 from rfl,
    pow_one] at hexp
  have hχ_sq : χ ^ 2 = 1 := orderPowChar_pow_eq_one he hdvd2 hg
  have hχ_ne1 : χ ≠ 1 := by
    simpa using orderPowChar_pow_ne_one he hdvd2 hg (le_refl 1) (by decide : 1 < 2)
  have hχ2_c : (χ ^ 2) c = 1 := by
    rw [hχ_sq, MulChar.one_apply (isUnit_iff_ne_zero.mpr hc)]
  have hjac : jacobiSum χ χ = -χ (-1) :=
    MulChar.jacobiSum_of_mul_eq_one (by rw [← sq, hχ_sq]) hχ_ne1
  rw [hχ2_c, one_mul, hjac] at hexp
  have hneg1_ne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hχ_neg1_sq : (χ (-1)) ^ 2 = 1 := by
    have hu : (-1 : F) = ((Units.mk0 (-1) hneg1_ne0 : Fˣ) : F) := rfl
    rw [hu, ← MulChar.pow_apply_coe, hχ_sq, MulChar.one_apply_coe]
  have hχ_neg1_iff : χ (-1) = 1 ↔ (-1 : F) ^ ((Nat.card F - 1) / 2) = 1 :=
    (orderPowChar_apply_eq_one_iff he hdvd2 hg hneg1_ne0).trans
      (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd2 hneg1_ne0)
  split_ifs with hmod4
  · have heven : Even ((Nat.card F - 1) / 2) := ⟨(Nat.card F - 1) / 4, by omega⟩
    rw [hχ_neg1_iff.mpr heven.neg_one_pow] at hexp
    apply Nat.cast_injective (R := ℂ)
    rw [hexp, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  · have hodd_div : Odd ((Nat.card F - 1) / 2) := ⟨Nat.card F / 4, by omega⟩
    have hneg1_ne1 : (-1 : F) ≠ 1 := fun h1 ↦ by
      have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
      have hdvd_char : ringChar F ∣ 2 := ringChar.dvd (by linear_combination -h1 : (2 : F) = 0)
      exact hchar ((Nat.dvd_prime Nat.prime_two).mp hdvd_char |>.resolve_left hp.ne_one)
    have hχ_ne_one : χ (-1) ≠ 1 := by
      rw [ne_eq, hχ_neg1_iff, hodd_div.neg_one_pow]
      exact hneg1_ne1
    rw [(sq_eq_one_iff.mp hχ_neg1_sq).resolve_left hχ_ne_one, neg_neg] at hexp
    apply Nat.cast_injective (R := ℂ)
    rw [hexp, Nat.cast_add, Nat.cast_one]

/-- Over a finite field $E$ of cardinality $|E| = q^2$ with $q$ odd, every nonzero $c \in E^\times$
has exactly $q^2 - 1$ representations $x^2 + y^2 = c$ in $E^2$. -/
theorem twoPowRepCount_two_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) {c : E} (hc : c ≠ 0) :
    twoPowRepCount E 2 c = q ^ 2 - 1 := by
  have hodd_E : Odd (Nat.card E) := hq ▸ hodd.pow
  have hchar : ringChar E ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd_E
  have hmod4 : Nat.card E % 4 = 1 := by
    rcases hodd with ⟨k, rfl⟩
    have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [hq, hsq]
    omega
  rw [twoPowRepCount_two_of_ne_zero hchar hc, ite_eq_left hmod4, hq]

end SumOfTwoSquares

end FiniteField
