module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.NumberTheory.Zsqrtd.Basic

import PaperLib.NumberTheory.Pell.GeneralizedPell.Basic
import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diophantine Quadruples in Quadratic Rings $\mathbb{Z}[\sqrt{4k + 2}]$

This module develops general infinitude criteria for Euler-type ring Diophantine quadruples over
integral domains of characteristic zero, together with modular obstructions and Pell-generated
infinite families of $D(n)$-quadruples in real quadratic rings $\mathbb{Z}[\sqrt{d}]$ with
$d \equiv 2 \pmod{4}$.

Over any integral domain $R$ of characteristic zero, we establish that scaling an infinite family
of $D(n)$-$k$-tuples by a nonzero element $w \in R$ yields infinitely many $D(w^2 n)$-$k$-tuples,
that any Euler factorization $3n = (c + \alpha)(c - \alpha)$ with $c \ne 0$ and $c^2 \ne 4n$
admitting infinitely many solutions $(a, r, b)$ to $a + 2r = c$ and $ab + n = r^2$ produces
infinitely many $D(n)$-quadruples, and that parameterized factorizations of $3n$ avoid the
exceptional loci $c = 0$ and $c^2 = 4n$ for all but at most six parameter values.

Specializing to $\mathbb{Z}[\sqrt{d}]$ with $d \equiv 2 \pmod{4}$, we prove Franušić's modular
obstruction showing that no $D(n)$-quadruple exists when $n$ has odd $\sqrt{d}$-coefficient or
satisfies $n \equiv (0, 2) \pmod{(4, 4)}$. Under the additional solvability of the Pellian
equations $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$, we prove the congruence $d \equiv 10 \pmod{48}$
and the exact congruence classes and infinitude of elements of norms $1, -1, 6, -6$ in
$\mathbb{Z}[\sqrt{d}]$, and establish the existence of infinitely many $D(n)$-quadruples for all
$n$ of the five forms $(4m + 1, 4k)$, $(4m + 1, 4k + 2)$, $(4m + 3, 4k)$, $(4m + 3, 4k + 2)$,
and $(4m + 2, 4k + 2)$.

## Main declarations

- `PaperLib.Finset.infinite_isRingDiophantineTuple_of_mul_sq`,
  `PaperLib.Finset.infinite_isRingDiophantineTuple_four_of_mul_sq`: scaling preserves infinitude
  of ring $D(n)$-$k$-tuples (and in particular quadruples) in any integral domain.
- `PaperLib.Finset.infinite_isRingDiophantineTuple_four_of_euler`: Euler-family infinitude
  criterion for ring $D(n)$-quadruples over an integral domain of characteristic zero.
- `PaperLib.Finset.exists_eulerFactor_of_infinite`,
  `PaperLib.Finset.ne_zero_and_sq_ne_four_mul_of_eulerFactor`: avoidance of $c = 0$ and
  $c^2 = 4n$ along infinite factorization parameter families.
- `PaperLib.Zsqrtd.not_exists_isRingDiophantineTuple_four_of_im_odd`,
  `PaperLib.Zsqrtd.not_exists_isRingDiophantineTuple_four_of_mod_four_zero_two`,
  `PaperLib.Zsqrtd.not_exists_isRingDiophantineTuple_four_of_obstruction`: Franušić's modular
  obstruction in $\mathbb{Z}[\sqrt{d}]$ for $d \equiv 2 \pmod{4}$.
- `PaperLib.Zsqrtd.not_isSquare_of_emod_four_eq_two`,
  `PaperLib.Zsqrtd.pos_of_exists_pell_neg_one`,
  `PaperLib.Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six`: consequences of $d \equiv 2 \pmod{4}$ and
  solvability of $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$.
- `PaperLib.Zsqrtd.norm_eq_one_mod_six`, `PaperLib.Zsqrtd.infinite_norm_eq_one_mod_six`,
  `PaperLib.Zsqrtd.infinite_norm_eq_one_mod_four`, `PaperLib.Zsqrtd.norm_eq_neg_one_mod_six`,
  `PaperLib.Zsqrtd.infinite_norm_eq_neg_one_mod_six`, `PaperLib.Zsqrtd.norm_eq_six_mod`,
  `PaperLib.Zsqrtd.infinite_norm_eq_six_signs`, `PaperLib.Zsqrtd.norm_eq_neg_six_mod`,
  `PaperLib.Zsqrtd.infinite_norm_eq_neg_six_signs`: norm-class congruences and infinitude in
  $\mathbb{Z}[\sqrt{d}]$ for norms $\pm 1$ and $\pm 6$.
- `PaperLib.Zsqrtd.infinite_isRingDiophantineTuple_four_of_mod_four_one_zero`,
  `PaperLib.Zsqrtd.infinite_isRingDiophantineTuple_four_of_mod_four_one_two`,
  `PaperLib.Zsqrtd.infinite_isRingDiophantineTuple_four_of_mod_four_three_zero`,
  `PaperLib.Zsqrtd.infinite_isRingDiophantineTuple_four_of_mod_four_three_two`,
  `PaperLib.Zsqrtd.infinite_isRingDiophantineTuple_four_of_mod_four_two_two`,
  `PaperLib.Zsqrtd.infinite_isRingDiophantineTuple_four_of_five_classes`: existence of infinitely
  many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ across the five non-excluded residue classes of
  Chakraborty, Gupta, and Hoque (2023).

## References

* Kalyan Chakraborty, Shubham Gupta, Azizul Hoque, *Diophantine $D(n)$-quadruples in
  $\mathbb{Z}[\sqrt{4k + 2}]$*, arXiv:2302.04145 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finset

/-! ### Scaling infinitude and Euler-type quadruple infinitude over integral domains -/

private lemma finite_quad_roots {R : Type*} [CommRing R] [IsDomain R]
    {A B C : R} (hA : A ≠ 0) :
    {x : R | A * x ^ 2 + B * x + C = 0}.Finite := by
  classical
  by_cases hne : ∃ x₀ : R, A * x₀ ^ 2 + B * x₀ + C = 0
  · rcases hne with ⟨x₀, hx₀⟩
    by_cases hne2 : ∃ x₁ : R, x₁ ≠ x₀ ∧ A * x₁ ^ 2 + B * x₁ + C = 0
    · rcases hne2 with ⟨x₁, h10, hx₁⟩
      refine (({x₀, x₁} : Finset R).finite_toSet).subset fun x hx ↦ ?_
      have hx' : A * x ^ 2 + B * x + C = 0 := hx
      have hsub0 : (x - x₀) * (A * (x + x₀) + B) = 0 := by
        linear_combination hx' - hx₀
      have hsub1 : (x₁ - x₀) * (A * (x₁ + x₀) + B) = 0 := by
        linear_combination hx₁ - hx₀
      have hB : A * (x₁ + x₀) + B = 0 :=
        (mul_eq_zero.mp hsub1).resolve_left (sub_ne_zero.mpr h10)
      rcases mul_eq_zero.mp hsub0 with h0 | h1
      · simp [sub_eq_zero.mp h0]
      · have hAx : A * (x - x₁) = 0 := by linear_combination h1 - hB
        have hx1 : x = x₁ := sub_eq_zero.mp ((mul_eq_zero.mp hAx).resolve_left hA)
        simp [hx1]
    · push Not at hne2
      refine (({x₀} : Finset R).finite_toSet).subset fun x hx ↦ ?_
      by_contra hne'
      exact hne2 x (by simpa using hne') hx
  · push Not at hne
    have hempty : {x : R | A * x ^ 2 + B * x + C = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem hne
    rw [hempty]
    exact Set.finite_empty

private lemma finite_biquad_roots {R : Type*} [CommRing R] [IsDomain R]
    {A B C : R} (hA : A ≠ 0) :
    {x : R | A * x ^ 4 + B * x ^ 2 + C = 0}.Finite := by
  have hY : {y : R | A * y ^ 2 + B * y + C = 0}.Finite := finite_quad_roots hA
  have hpre : {x : R | A * x ^ 4 + B * x ^ 2 + C = 0} ⊆
      ⋃ y ∈ {y : R | A * y ^ 2 + B * y + C = 0}, {x : R | x ^ 2 = y} := by
    intro x hx
    have hx' : A * x ^ 4 + B * x ^ 2 + C = 0 := hx
    exact Set.mem_biUnion (show A * (x ^ 2) ^ 2 + B * x ^ 2 + C = 0 by linear_combination hx') rfl
  refine (hY.biUnion fun y _ ↦ ?_).subset hpre
  have hsq : {x : R | x ^ 2 = y} = {x : R | (1 : R) * x ^ 2 + 0 * x + (-y) = 0} := by
    ext x
    simp [add_neg_eq_zero]
  rw [hsq]
  exact finite_quad_roots one_ne_zero

/-- In an integral domain $R$, if there exist infinitely many ring $D(n)$-$k$-tuples, then for any
nonzero $w \in R$ there exist infinitely many ring $D(w^2 n)$-$k$-tuples. -/
theorem infinite_isRingDiophantineTuple_of_mul_sq {R : Type*} [CommRing R] [IsDomain R]
    {n w : R} {k : ℕ} (hinf : {S : Finset R | IsRingDiophantineTuple S n k}.Infinite)
    (hw : w ≠ 0) : {S : Finset R | IsRingDiophantineTuple S (w ^ 2 * n) k}.Infinite := by
  classical
  have hinj : Function.Injective (fun S : Finset R ↦ S.image (w * ·)) := by
    intro S₁ S₂ hS
    have hS' : S₁.image (w * ·) = S₂.image (w * ·) := hS
    ext x
    constructor
    · intro hx
      have hmem : w * x ∈ S₂.image (w * ·) := hS' ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      exact mul_left_cancel₀ hw hyx ▸ hy
    · intro hx
      have hmem : w * x ∈ S₁.image (w * ·) := hS'.symm ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      exact mul_left_cancel₀ hw hyx ▸ hy
  refine (hinf.image hinj.injOn).mono ?_
  rintro T ⟨S, hS, rfl⟩
  exact hS.image_mul_left hw

/-- In an integral domain $R$, if there exist infinitely many ring $D(n)$-quadruples, then for any
nonzero $w \in R$ there exist infinitely many ring $D(w^2 n)$-quadruples. -/
theorem infinite_isRingDiophantineTuple_four_of_mul_sq {R : Type*} [CommRing R] [IsDomain R]
    {n w : R} (hinf : {S : Finset R | IsRingDiophantineTuple S n 4}.Infinite) (hw : w ≠ 0) :
    {S : Finset R | IsRingDiophantineTuple S (w ^ 2 * n) 4}.Infinite :=
  infinite_isRingDiophantineTuple_of_mul_sq hinf hw

/-- **Euler-family infinitude criterion**: over an integral domain $R$ of characteristic zero,
suppose $3n = (c + \alpha)(c - \alpha)$ with $c \ne 0$ and $c^2 \ne 4n$. If an infinite set
$A \subseteq R$ has the property that every $a \in A$ admits $r, b \in R$ satisfying $a + 2r = c$
and $ab + n = r^2$, then $R$ contains infinitely many ring $D(n)$-quadruples. -/
theorem infinite_isRingDiophantineTuple_four_of_euler {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {n c α : R} (h3n : 3 * n = (c + α) * (c - α)) (hc : c ≠ 0)
    (hc2 : c ^ 2 ≠ 4 * n) {A : Set R} (hA : A.Infinite)
    (hrel : ∀ a ∈ A, ∃ r b : R, a + 2 * r = c ∧ a * b + n = r ^ 2) :
    {S : Finset R | IsRingDiophantineTuple S n 4}.Infinite := by
  classical
  let K : R := c ^ 2 - 4 * n
  have hK : K ≠ 0 := sub_ne_zero.mpr hc2
  have h3ne : (3 : R) ≠ 0 := by norm_num
  have hneg3 : (-3 : R) ≠ 0 := neg_ne_zero.mpr h3ne
  have hneg1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let S₀ : Set R := {0}
  let S₁ : Set R := {a : R | 1 * a ^ 2 + (-2 * c) * a + K = 0}
  let S₂ : Set R := {a : R | 1 * a ^ 2 + (2 * c) * a + K = 0}
  let S₃ : Set R := {a : R | 3 * a ^ 2 + (2 * c) * a + (-K) = 0}
  let S₄ : Set R := {a : R | (-3) * a ^ 2 + (2 * c) * a + K = 0}
  let S₅ : Set R := {a : R | (-1) * a ^ 2 + 0 * a + K = 0}
  let S₆ : Set R := {a : R | (-1) * a ^ 2 + (2 * c) * a + 3 * K = 0}
  let S₇ : Set R := {a : R | (-1) * a ^ 2 + (-2 * c) * a + 3 * K = 0}
  let bad : Set R := ((((((S₀ ∪ S₁) ∪ S₂) ∪ S₃) ∪ S₄) ∪ S₅) ∪ S₆) ∪ S₇
  have hbad : bad.Finite :=
    (((((((Set.finite_singleton 0).union (finite_quad_roots one_ne_zero)).union
      (finite_quad_roots one_ne_zero)).union
      (finite_quad_roots h3ne)).union
      (finite_quad_roots hneg3)).union
      (finite_quad_roots hneg1)).union
      (finite_quad_roots hneg1)).union
      (finite_quad_roots hneg1)
  have hgood : (A \ bad).Infinite := hA.sdiff hbad
  intro hfin
  have hunion : (⋃ S ∈ {S : Finset R | IsRingDiophantineTuple S n 4}, (S : Set R)).Finite :=
    hfin.biUnion fun S _ ↦ S.finite_toSet
  refine hgood (hunion.subset fun a ha ↦ ?_)
  rcases hrel a ha.1 with ⟨r, b, hcr, hrb⟩
  have hnot : a ∉ bad := ha.2
  have ha0 : a ≠ 0 :=
    fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  have h4ab : 4 * a * b = a ^ 2 - 2 * c * a + K := by
    dsimp only [K]
    linear_combination (2 * r + c - a) * hcr + 4 * hrb
  have hb0 : b ≠ 0 := by
    intro hb
    have hq : a ∈ S₁ := by
      change 1 * a ^ 2 + (-2 * c) * a + K = 0
      linear_combination -h4ab + 4 * a * hb
    exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq)))))))
  have hq3 : a + b + 2 * r ≠ 0 := by
    intro h
    have hbc : b + c = 0 := by linear_combination h - hcr
    have hq : a ∈ S₂ := by
      change 1 * a ^ 2 + (2 * c) * a + K = 0
      linear_combination -h4ab + 4 * a * hbc
    exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))))
  have hq4 : a + 4 * b + 4 * r ≠ 0 := by
    intro h
    have haK : a * (a + 4 * b + 4 * r) = K := by
      dsimp only [K]
      linear_combination (a + 2 * r + c) * hcr + 4 * hrb
    exact hK (by rw [← haK, h, mul_zero])
  have hab : a ≠ b := by
    intro h
    have hq : a ∈ S₃ := by
      change 3 * a ^ 2 + (2 * c) * a + (-K) = 0
      linear_combination h4ab + 4 * a * h
    exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq)))))
  have hac : a ≠ a + b + 2 * r := by
    intro h
    have hbc : b + c - a = 0 := by linear_combination -h - hcr
    have hq : a ∈ S₄ := by
      change (-3) * a ^ 2 + (2 * c) * a + K = 0
      linear_combination -h4ab + 4 * a * hbc
    exact hnot (Or.inl (Or.inl (Or.inl (Or.inr hq))))
  have had : a ≠ a + 4 * b + 4 * r := by
    intro h
    have h2 : 4 * b + 2 * c - 2 * a = 0 := by linear_combination -h - 2 * hcr
    have hq : a ∈ S₅ := by
      change (-1) * a ^ 2 + 0 * a + K = 0
      linear_combination -h4ab + a * h2
    exact hnot (Or.inl (Or.inl (Or.inr hq)))
  have hbc : b ≠ a + b + 2 * r := by
    intro h
    exact hc (by linear_combination -h - hcr)
  have hbd : b ≠ a + 4 * b + 4 * r := by
    intro h
    have h2 : 3 * b + 2 * c - a = 0 := by linear_combination -h - 2 * hcr
    have hq : a ∈ S₆ := by
      change (-1) * a ^ 2 + (2 * c) * a + 3 * K = 0
      linear_combination -3 * h4ab + 4 * a * h2
    exact hnot (Or.inl (Or.inr hq))
  have hcd : a + b + 2 * r ≠ a + 4 * b + 4 * r := by
    intro h
    have h2 : 3 * b + c - a = 0 := by linear_combination -h - hcr
    have hq : a ∈ S₇ := by
      change (-1) * a ^ 2 + (-2 * c) * a + 3 * K = 0
      linear_combination -3 * h4ab + 4 * a * h2
    exact hnot (Or.inr hq)
  have h3n' : 3 * n = (a + 2 * r + α) * (a + 2 * r - α) := by rw [hcr]; exact h3n
  have hquad : IsRingDiophantineTuple ({a, b, a + b + 2 * r, a + 4 * b + 4 * r} : Finset R) n 4 :=
    isRingDiophantineTuple_eulerQuadruple hrb h3n' ha0 hb0 hq3 hq4 hab hac had hbc hbd hcd
  exact Set.mem_biUnion hquad (by simp)

/-- Given an infinite parameter set $U$ in an integral domain $R$ and $\mu \ne 0$, there exists
$u \in U$ with $u \ne 0$, $\mu u^2 + \lambda q \ne 0$, and
$(\mu u^2 + \lambda q)^2 \ne 16 n u^2$. -/
theorem exists_eulerFactor_of_infinite {R : Type*} [CommRing R] [IsDomain R]
    {μ lam q n : R} (hμ : μ ≠ 0) {U : Set R} (hU : U.Infinite) :
    ∃ u ∈ U, u ≠ 0 ∧ μ * u ^ 2 + lam * q ≠ 0 ∧
      (μ * u ^ 2 + lam * q) ^ 2 ≠ 16 * n * u ^ 2 := by
  let bad : Set R :=
    ({0} ∪ {u : R | μ * u ^ 2 + 0 * u + lam * q = 0}) ∪
    {u : R | μ ^ 2 * u ^ 4 + (2 * μ * lam * q - 16 * n) * u ^ 2 + (lam * q) ^ 2 = 0}
  have hbad : bad.Finite :=
    ((Set.finite_singleton 0).union (finite_quad_roots hμ)).union
      (finite_biquad_roots (pow_ne_zero 2 hμ))
  obtain ⟨u, huU, hubad⟩ := (hU.sdiff hbad).nonempty
  refine ⟨u, huU, ?_, ?_, ?_⟩
  · intro h0
    exact hubad (Or.inl (Or.inl h0))
  · intro h1
    exact hubad (Or.inl (Or.inr (show μ * u ^ 2 + 0 * u + lam * q = 0 by linear_combination h1)))
  · intro h2
    exact hubad (Or.inr (show μ ^ 2 * u ^ 4 + (2 * μ * lam * q - 16 * n) * u ^ 2 +
      (lam * q) ^ 2 = 0 by linear_combination h2))

/-- If $u v = \lambda$ and $2 c = \mu u + v q$ in a commutative ring $R$, then the nonvanishing
conditions $\mu u^2 + \lambda q \ne 0$ and $(\mu u^2 + \lambda q)^2 \ne 16 n u^2$ imply
$c \ne 0$ and $c^2 \ne 4n$. -/
theorem ne_zero_and_sq_ne_four_mul_of_eulerFactor {R : Type*} [CommRing R]
    {u v μ lam q n c : R} (huv : u * v = lam) (h2c : 2 * c = μ * u + v * q)
    (h1 : μ * u ^ 2 + lam * q ≠ 0) (h2 : (μ * u ^ 2 + lam * q) ^ 2 ≠ 16 * n * u ^ 2) :
    c ≠ 0 ∧ c ^ 2 ≠ 4 * n := by
  have h2uc : 2 * u * c = μ * u ^ 2 + lam * q := by
    linear_combination u * h2c + q * huv
  refine ⟨fun hc ↦ h1 (by linear_combination -h2uc + 2 * u * hc), fun hc2 ↦ h2 ?_⟩
  linear_combination -(2 * u * c + μ * u ^ 2 + lam * q) * h2uc + 4 * u ^ 2 * hc2

end PaperLib.Finset

namespace PaperLib.Zsqrtd

/-! ### Franušić's modular obstruction in $\mathbb{Z}[\sqrt{4k + 2}]$ -/

private lemma im_sq_even {d : ℤ} (z : ℤ√d) : (z * z).im % 2 = 0 := by
  have h : (z * z).im = 2 * (z.re * z.im) := by
    rw [Zsqrtd.im_mul]; ring
  omega

/-- If $n \in \mathbb{Z}[\sqrt{d}]$ has odd $\sqrt{d}$-coefficient, then no $D(n)$-quadruple
exists in $\mathbb{Z}[\sqrt{d}]$. -/
theorem not_exists_isRingDiophantineTuple_four_of_im_odd {d : ℤ} {n : ℤ√d}
    (hn : n.im % 2 = 1) :
    ¬ ∃ S : Finset (ℤ√d), PaperLib.Finset.IsRingDiophantineTuple S n 4 := by
  rintro ⟨S, hS⟩
  let f : ℤ√d → Fin 3 := fun z ↦
    if z.re % 2 = 0 then ⟨0, by decide⟩
    else if z.im % 2 = 0 then ⟨1, by decide⟩
    else ⟨2, by decide⟩
  have hzero : ∀ z ∈ S, ¬ (z.re % 2 = 0 ∧ z.im % 2 = 0) := by
    intro z hz ⟨hre, him⟩
    have hcard : 1 < S.card := by rw [hS.card_eq]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
    have hw_ex : ∃ w ∈ S, z ≠ w :=
      if hzu : z = u then ⟨v, hv, hzu ▸ huv⟩ else ⟨u, hu, hzu⟩
    rcases hw_ex with ⟨w, hw, hzw⟩
    rcases hS.isSquare_of_ne hz hw hzw with ⟨r, hr⟩
    have hmul : (z * w + n).im = (r * r).im := congrArg Zsqrtd.im hr
    rw [Zsqrtd.im_add, Zsqrtd.im_mul] at hmul
    have hre2 : (r * r).im % 2 = 0 := im_sq_even r
    obtain ⟨qz, hqz⟩ : ∃ qz, z.re = 2 * qz := ⟨z.re / 2, by omega⟩
    obtain ⟨qi, hqi⟩ : ∃ qi, z.im = 2 * qi := ⟨z.im / 2, by omega⟩
    have h2 : z.re * w.im + z.im * w.re = 2 * (qz * w.im + qi * w.re) := by rw [hqz, hqi]; ring
    omega
  have hinj : Set.InjOn f (S : Set (ℤ√d)) := by
    intro a ha b hb hfab
    by_contra hab
    rcases hS.isSquare_of_ne ha hb hab with ⟨r, hr⟩
    have hmul : (a * b + n).im = (r * r).im := congrArg Zsqrtd.im hr
    rw [Zsqrtd.im_add, Zsqrtd.im_mul] at hmul
    have hre2 : (r * r).im % 2 = 0 := im_sq_even r
    have ha0 := hzero a ha
    have hb0 := hzero b hb
    obtain ⟨qar, hqar⟩ : ∃ q, a.re = 2 * q + a.re % 2 := ⟨a.re / 2, by omega⟩
    obtain ⟨qai, hqai⟩ : ∃ q, a.im = 2 * q + a.im % 2 := ⟨a.im / 2, by omega⟩
    obtain ⟨qbr, hqbr⟩ : ∃ q, b.re = 2 * q + b.re % 2 := ⟨b.re / 2, by omega⟩
    obtain ⟨qbi, hqbi⟩ : ∃ q, b.im = 2 * q + b.im % 2 := ⟨b.im / 2, by omega⟩
    have hexp : a.re * b.im + a.im * b.re =
        2 * (qar * b.im + (a.re % 2) * qbi + qai * b.re + (a.im % 2) * qbr) +
          ((a.re % 2) * (b.im % 2) + (a.im % 2) * (b.re % 2)) := by
      linear_combination b.im * hqar + (a.re % 2) * hqbi + b.re * hqai + (a.im % 2) * hqbr
    have ha_re : a.re % 2 = 0 ∨ a.re % 2 = 1 := by omega
    have ha_im : a.im % 2 = 0 ∨ a.im % 2 = 1 := by omega
    have hb_re : b.re % 2 = 0 ∨ b.re % 2 = 1 := by omega
    have hb_im : b.im % 2 = 0 ∨ b.im % 2 = 1 := by omega
    rcases ha_re with har | har <;> rcases ha_im with hai | hai <;>
      rcases hb_re with hbr | hbr <;> rcases hb_im with hbi | hbi
    all_goals simp only [f, har, hai, hbr, hbi, ↓reduceIte, one_ne_zero, Fin.mk.injEq] at hfab
    all_goals try exact ha0 ⟨har, hai⟩
    all_goals try exact hb0 ⟨hbr, hbi⟩
    all_goals try omega
    all_goals rw [har, hai, hbr, hbi] at hexp; omega
  have hle : S.card ≤ (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [hS.card_eq] at hle
  simp at hle

private def modFourColorFin (x y : Fin 4) : Fin 3 :=
  match x.val, y.val with
  | 0, 2 | 2, 0 | 2, 2 => ⟨1, by decide⟩
  | 1, 2 | 1, 3 | 2, 1 | 2, 3 | 3, 0 | 3, 3 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def isSqModFour (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 0) || (u.val == 1 && v.val == 0) ||
  (u.val == 2 && v.val == 0) || (u.val == 3 && v.val == 2)

private lemma modFourColorFin_ne_of_isSqModFour (a₁ a₂ b₁ b₂ : Fin 4)
    (h : isSqModFour ⟨(a₁.val * b₁.val + 2 * a₂.val * b₂.val) % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(a₁.val * b₂.val + a₂.val * b₁.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ = true) :
    modFourColorFin a₁ a₂ ≠ modFourColorFin b₁ b₂ := by
  fin_cases a₁ <;> revert a₂ b₁ b₂ h <;> decide

private lemma isSqModFour_sq (u v : Fin 4) :
    isSqModFour ⟨(u.val * u.val + 2 * v.val * v.val) % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(2 * u.val * v.val) % 4, Nat.mod_lt _ (by decide)⟩ = true := by
  fin_cases u <;> fin_cases v <;> decide

private lemma isSqModFour_of_sq {d : ℤ} (hd4 : d % 4 = 2) (r : ℤ√d) :
    isSqModFour ⟨((r * r).re % 4).toNat, by omega⟩
      ⟨((r * r).im % 4).toNat, by omega⟩ = true := by
  have hre : (r * r).re = r.re * r.re + d * r.im * r.im := Zsqrtd.re_mul r r
  have him : (r * r).im = 2 * r.re * r.im := by rw [Zsqrtd.im_mul]; ring
  obtain ⟨qd, hqd⟩ : ∃ q, d = 4 * q + 2 := ⟨d / 4, by omega⟩
  obtain ⟨qr, hqr⟩ : ∃ q, r.re = 4 * q + r.re % 4 := ⟨r.re / 4, by omega⟩
  obtain ⟨qi, hqi⟩ : ∃ q, r.im = 4 * q + r.im % 4 := ⟨r.im / 4, by omega⟩
  have hre_e : (r * r).re =
      4 * (4 * qr ^ 2 + 2 * qr * (r.re % 4) + qd * (4 * qi + r.im % 4) ^ 2 +
        2 * (4 * qi ^ 2 + 2 * qi * (r.im % 4))) +
      ((r.re % 4) * (r.re % 4) + 2 * (r.im % 4) * (r.im % 4)) := by
    rw [hre]
    linear_combination (r.re + 4 * qr + r.re % 4) * hqr +
      (4 * qd + 2) * (r.im + 4 * qi + r.im % 4) * hqi + r.im ^ 2 * hqd
  have him_e : (r * r).im =
      4 * (2 * qr * r.im + 2 * (r.re % 4) * qi) + 2 * (r.re % 4) * (r.im % 4) := by
    rw [him]
    linear_combination 2 * r.im * hqr + 2 * (r.re % 4) * hqi
  have h1 : ((r * r).re % 4).toNat =
      ((r.re % 4).toNat * (r.re % 4).toNat + 2 * (r.im % 4).toNat * (r.im % 4).toNat) % 4 := by
    have hre_mod : (r * r).re % 4 =
        ((r.re % 4) * (r.re % 4) + 2 * (r.im % 4) * (r.im % 4)) % 4 := by omega
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
    exact hre_mod
  have h2 : ((r * r).im % 4).toNat = (2 * (r.re % 4).toNat * (r.im % 4).toNat) % 4 := by
    have him_mod : (r * r).im % 4 = (2 * (r.re % 4) * (r.im % 4)) % 4 := by omega
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
    exact him_mod
  let u : Fin 4 := ⟨(r.re % 4).toNat, by omega⟩
  let v : Fin 4 := ⟨(r.im % 4).toNat, by omega⟩
  have hfin1 : (⟨((r * r).re % 4).toNat, by omega⟩ : Fin 4) =
      ⟨(u.val * u.val + 2 * v.val * v.val) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
  have hfin2 : (⟨((r * r).im % 4).toNat, by omega⟩ : Fin 4) =
      ⟨(2 * u.val * v.val) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h2
  rw [hfin1, hfin2]
  exact isSqModFour_sq u v

/-- If $d \equiv 2 \pmod{4}$ and $n \equiv (0, 2) \pmod{(4, 4)}$ in $\mathbb{Z}[\sqrt{d}]$, then
no $D(n)$-quadruple exists in $\mathbb{Z}[\sqrt{d}]$. -/
theorem not_exists_isRingDiophantineTuple_four_of_mod_four_zero_two {d : ℤ} (hd4 : d % 4 = 2)
    {n : ℤ√d} (hn_re : n.re % 4 = 0) (hn_im : n.im % 4 = 2) :
    ¬ ∃ S : Finset (ℤ√d), PaperLib.Finset.IsRingDiophantineTuple S n 4 := by
  rintro ⟨S, hS⟩
  let col : ℤ√d → Fin 3 := fun z ↦
    modFourColorFin ⟨(z.re % 4).toNat, by omega⟩ ⟨(z.im % 4).toNat, by omega⟩
  have hinj : Set.InjOn col (S : Set (ℤ√d)) := by
    intro a ha b hb hfab
    by_contra hab
    rcases hS.isSquare_of_ne ha hb hab with ⟨r, hr⟩
    have hsq := isSqModFour_of_sq hd4 r
    obtain ⟨qd, hqd⟩ : ∃ q, d = 4 * q + 2 := ⟨d / 4, by omega⟩
    obtain ⟨qnr, hqnr⟩ : ∃ q, n.re = 4 * q := ⟨n.re / 4, by omega⟩
    obtain ⟨qni, hqni⟩ : ∃ q, n.im = 4 * q + 2 := ⟨n.im / 4, by omega⟩
    obtain ⟨qar, hqar⟩ : ∃ q, a.re = 4 * q + a.re % 4 := ⟨a.re / 4, by omega⟩
    obtain ⟨qai, hqai⟩ : ∃ q, a.im = 4 * q + a.im % 4 := ⟨a.im / 4, by omega⟩
    obtain ⟨qbr, hqbr⟩ : ∃ q, b.re = 4 * q + b.re % 4 := ⟨b.re / 4, by omega⟩
    obtain ⟨qbi, hqbi⟩ : ∃ q, b.im = 4 * q + b.im % 4 := ⟨b.im / 4, by omega⟩
    have hre_eq : (r * r).re = a.re * b.re + d * a.im * b.im + n.re := by
      have := congrArg Zsqrtd.re hr.symm; rwa [Zsqrtd.re_add, Zsqrtd.re_mul] at this
    have him_eq : (r * r).im = a.re * b.im + a.im * b.re + n.im := by
      have := congrArg Zsqrtd.im hr.symm; rwa [Zsqrtd.im_add, Zsqrtd.im_mul] at this
    have hre_e : (r * r).re =
        4 * (qar * b.re + (a.re % 4) * qbr + qd * a.im * b.im +
          2 * qai * b.im + 2 * (a.im % 4) * qbi + qnr) +
        ((a.re % 4) * (b.re % 4) + 2 * (a.im % 4) * (b.im % 4)) := by
      rw [hre_eq, hqnr]
      linear_combination b.re * hqar + (a.re % 4) * hqbr +
        2 * b.im * hqai + 2 * (a.im % 4) * hqbi + (a.im * b.im) * hqd
    have him_e : (r * r).im =
        4 * (qar * b.im + (a.re % 4) * qbi + qai * b.re + (a.im % 4) * qbr + qni) +
        ((a.re % 4) * (b.im % 4) + (a.im % 4) * (b.re % 4) + 2) := by
      rw [him_eq, hqni]
      linear_combination b.im * hqar + (a.re % 4) * hqbi + b.re * hqai + (a.im % 4) * hqbr
    have hre_nat : ((r * r).re % 4).toNat =
        ((a.re % 4).toNat * (b.re % 4).toNat + 2 * (a.im % 4).toNat * (b.im % 4).toNat) % 4 := by
      have h1 : (r * r).re % 4 = ((a.re % 4) * (b.re % 4) + 2 * (a.im % 4) * (b.im % 4)) % 4 := by
        omega
      zify
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
      exact h1
    have him_nat : ((r * r).im % 4).toNat =
        ((a.re % 4).toNat * (b.im % 4).toNat + (a.im % 4).toNat * (b.re % 4).toNat + 2) % 4 := by
      have h1 : (r * r).im % 4 =
          ((a.re % 4) * (b.im % 4) + (a.im % 4) * (b.re % 4) + 2) % 4 := by omega
      zify
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
      exact h1
    have hsq' : isSqModFour
        ⟨((a.re % 4).toNat * (b.re % 4).toNat + 2 * (a.im % 4).toNat * (b.im % 4).toNat) % 4,
          Nat.mod_lt _ (by decide)⟩
        ⟨((a.re % 4).toNat * (b.im % 4).toNat + (a.im % 4).toNat * (b.re % 4).toNat + 2) % 4,
          Nat.mod_lt _ (by decide)⟩ = true := by
      have hfin1 : (⟨((r * r).re % 4).toNat, by omega⟩ : Fin 4) =
          ⟨((a.re % 4).toNat * (b.re % 4).toNat + 2 * (a.im % 4).toNat * (b.im % 4).toNat) % 4,
            Nat.mod_lt _ (by decide)⟩ := Fin.ext hre_nat
      have hfin2 : (⟨((r * r).im % 4).toNat, by omega⟩ : Fin 4) =
          ⟨((a.re % 4).toNat * (b.im % 4).toNat + (a.im % 4).toNat * (b.re % 4).toNat + 2) % 4,
            Nat.mod_lt _ (by decide)⟩ := Fin.ext him_nat
      rw [hfin1, hfin2] at hsq
      exact hsq
    exact modFourColorFin_ne_of_isSqModFour
      ⟨(a.re % 4).toNat, by omega⟩ ⟨(a.im % 4).toNat, by omega⟩
      ⟨(b.re % 4).toNat, by omega⟩ ⟨(b.im % 4).toNat, by omega⟩ hsq' hfab
  have hle : S.card ≤ (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_le_card_of_injOn col (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [hS.card_eq] at hle
  simp at hle

/-- **Franušić's modular obstruction**: for $d \equiv 2 \pmod{4}$, if $n \in \mathbb{Z}[\sqrt{d}]$
has odd $\sqrt{d}$-coefficient or satisfies $n \equiv (0, 2) \pmod{(4, 4)}$, then no
$D(n)$-quadruple exists in $\mathbb{Z}[\sqrt{d}]$. -/
theorem not_exists_isRingDiophantineTuple_four_of_obstruction {d : ℤ} (hd4 : d % 4 = 2)
    {n : ℤ√d} (hn : n.im % 2 = 1 ∨ (n.re % 4 = 0 ∧ n.im % 4 = 2)) :
    ¬ ∃ S : Finset (ℤ√d), PaperLib.Finset.IsRingDiophantineTuple S n 4 := by
  rcases hn with hodd | ⟨hre, him⟩
  · exact not_exists_isRingDiophantineTuple_four_of_im_odd hodd
  · exact not_exists_isRingDiophantineTuple_four_of_mod_four_zero_two hd4 hre him

/-! ### Pellian norm classes in $\mathbb{Z}[\sqrt{d}]$ for $d \equiv 2 \pmod{4}$ -/

/-- No integer congruent to $2 \pmod{4}$ is a perfect square. -/
theorem not_isSquare_of_emod_four_eq_two {d : ℤ} (hd4 : d % 4 = 2) : ¬ IsSquare d := by
  rintro ⟨k, rfl⟩
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hsq : (k * k) % 4 = (k % 4 * (k % 4)) % 4 := Int.mul_emod k k 4
  rcases hk with hk | hk | hk | hk <;> rw [hk] at hsq <;> omega

/-- If $x^2 - d y^2 = -1$ has an integer solution, then $d > 0$. -/
theorem pos_of_exists_pell_neg_one {d : ℤ} (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    0 < d := by
  rcases hneg1 with ⟨x, y, hxy⟩
  have h1 : 0 ≤ x ^ 2 := sq_nonneg x
  have h2 : 0 ≤ y ^ 2 := sq_nonneg y
  nlinarith

private lemma sq_emod_three (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hsq : x ^ 2 % 3 = (x % 3 * (x % 3)) % 3 := by rw [sq]; exact Int.mul_emod x x 3
  rcases h with h | h | h <;> rw [h] at hsq <;> omega

private lemma emod_three_eq_zero_of_sq {x : ℤ} (hx : x ^ 2 % 3 = 0) : x % 3 = 0 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hsq : x ^ 2 % 3 = (x % 3 * (x % 3)) % 3 := by rw [sq]; exact Int.mul_emod x x 3
  rcases h with h | h | h <;> rw [h] at hsq <;> omega

private lemma sq_emod_eight_of_odd {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have hsq : x ^ 2 % 8 = (x % 8 * (x % 8)) % 8 := by rw [sq]; exact Int.mul_emod x x 8
  rcases h with h | h | h | h <;> rw [h] at hsq <;> omega

private lemma sq_emod_sixteen_of_even {x : ℤ} (hx : x % 2 = 0) :
    x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 4 := by
  have hsq : x ^ 2 % 16 = (x % 16 * (x % 16)) % 16 := by rw [sq]; exact Int.mul_emod x x 16
  have h16 : x % 16 = 0 ∨ x % 16 = 2 ∨ x % 16 = 4 ∨ x % 16 = 6 ∨
      x % 16 = 8 ∨ x % 16 = 10 ∨ x % 16 = 12 ∨ x % 16 = 14 := by omega
  rcases h16 with h16 | h16 | h16 | h16 | h16 | h16 | h16 | h16 <;> rw [h16] at hsq <;> omega

private lemma mul_odd_sq_emod_sixteen {d y : ℤ} (hd2 : d % 2 = 0) (hy : y % 2 = 1) :
    (d * y ^ 2) % 16 = d % 16 := by
  have hy8 := sq_emod_eight_of_odd hy
  obtain ⟨t, ht⟩ : ∃ t, y ^ 2 = 8 * t + 1 := ⟨y ^ 2 / 8, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 2 * q := ⟨d / 2, by omega⟩
  have h : d * y ^ 2 = 16 * (qd * t) + d := by
    rw [ht]; linear_combination (8 * t) * hqd
  omega

/-- If $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are solvable in
integers, then $d \equiv 10 \pmod{48}$. -/
theorem emod_48_eq_ten_of_pell_neg_one_six {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    d % 48 = 10 := by
  rcases hneg1 with ⟨x₁, y₁, h₁⟩
  rcases h6 with ⟨x₂, y₂, h₂⟩
  have hd3 : d % 3 = 1 := by
    have hr : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · exfalso
      have hx1 := sq_emod_three x₁
      have hdy : (d * y₁ ^ 2) % 3 = 0 := by rw [Int.mul_emod, h0]; simp
      omega
    · exact h1
    · exfalso
      have hx2 := sq_emod_three x₂
      have hy2 := sq_emod_three y₂
      have hdy : (d * y₂ ^ 2) % 3 = (2 * (y₂ ^ 2 % 3)) % 3 := by rw [Int.mul_emod, h2]
      have hx2_3 : x₂ % 3 = 0 := emod_three_eq_zero_of_sq (by omega)
      have hy2_3 : y₂ % 3 = 0 := emod_three_eq_zero_of_sq (by omega)
      obtain ⟨u, hu⟩ : ∃ u, x₂ = 3 * u := ⟨x₂ / 3, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, y₂ = 3 * v := ⟨y₂ / 3, by omega⟩
      rw [hu, hv] at h₂
      have : 9 * (u ^ 2 - d * v ^ 2) = 6 := by linear_combination h₂
      omega
  have hd8 : d % 8 = 2 := by
    have hx1_odd : x₁ % 2 = 1 := by
      have hdy : (d * y₁ ^ 2) % 2 = 0 := by
        rw [Int.mul_emod, show d % 2 = 0 by omega]; simp
      have hsq : x₁ ^ 2 % 2 = (x₁ % 2 * (x₁ % 2)) % 2 := by
        rw [sq]; exact Int.mul_emod x₁ x₁ 2
      have hx : x₁ % 2 = 0 ∨ x₁ % 2 = 1 := by omega
      rcases hx with hx | hx <;> rw [hx] at hsq <;> omega
    have hx1_8 : x₁ ^ 2 % 8 = 1 := sq_emod_eight_of_odd hx1_odd
    have hy1_odd : y₁ % 2 = 1 := by
      by_contra h
      obtain ⟨v, hv⟩ : ∃ v, y₁ = 2 * v := ⟨y₁ / 2, by omega⟩
      obtain ⟨qd, hqd⟩ : ∃ q, d = 2 * q := ⟨d / 2, by omega⟩
      have hdv : d * y₁ ^ 2 = 8 * (qd * v ^ 2) := by rw [hv, hqd]; ring
      omega
    have hy1_8 : y₁ ^ 2 % 8 = 1 := sq_emod_eight_of_odd hy1_odd
    have hdy8 : (d * y₁ ^ 2) % 8 = d % 8 := by rw [Int.mul_emod, hy1_8]; simp
    omega
  have hd16 : d % 16 = 10 := by
    have hx2_even : x₂ % 2 = 0 := by
      have hdy : (d * y₂ ^ 2) % 2 = 0 := by
        rw [Int.mul_emod, show d % 2 = 0 by omega]; simp
      have hsq : x₂ ^ 2 % 2 = (x₂ % 2 * (x₂ % 2)) % 2 := by
        rw [sq]; exact Int.mul_emod x₂ x₂ 2
      have hx : x₂ % 2 = 0 ∨ x₂ % 2 = 1 := by omega
      rcases hx with hx | hx <;> rw [hx] at hsq <;> omega
    have hx2_16 := sq_emod_sixteen_of_even hx2_even
    have hy2_odd : y₂ % 2 = 1 := by
      by_contra h
      obtain ⟨v, hv⟩ : ∃ v, y₂ = 2 * v := ⟨y₂ / 2, by omega⟩
      have hdv : d * y₂ ^ 2 = 4 * (d * v ^ 2) := by rw [hv]; ring
      omega
    have hdy16 := mul_odd_sq_emod_sixteen (d := d) (by omega) hy2_odd
    have hsub : d * y₂ ^ 2 = x₂ ^ 2 - 6 := by linear_combination -h₂
    rw [hsub] at hdy16
    rcases hx2_16 with hx16 | hx16
    · omega
    · exfalso; omega
  omega

private lemma emod_two_of_sq_sub {d x y C : ℤ} (hd2 : d % 2 = 0)
    (heq : x ^ 2 - d * y ^ 2 = C) : x % 2 = C % 2 := by
  have hdy2 : (d * y ^ 2) % 2 = 0 := by rw [Int.mul_emod, hd2]; simp
  have hsq : x ^ 2 % 2 = (x % 2 * (x % 2)) % 2 := by rw [sq]; exact Int.mul_emod x x 2
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] at hsq <;> omega

private lemma im_odd_of_sq_sub_two_mod_four {d x y C : ℤ} (heq : x ^ 2 - d * y ^ 2 = C)
    (hx2 : x % 2 = 0) (hC : C % 4 = 2) : y % 2 = 1 := by
  by_contra h
  obtain ⟨v, hv⟩ : ∃ v, y = 2 * v := ⟨y / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
  rw [hu, hv] at heq
  have : 4 * (u ^ 2 - d * v ^ 2) = C := by linear_combination heq
  omega

private lemma not_three_dvd_of_sq_sub_pm_six {d x y C : ℤ} (hd3 : d % 3 = 1)
    (heq : x ^ 2 - d * y ^ 2 = C) (hC9 : C % 9 = 6 ∨ C % 9 = 3) :
    x % 3 ≠ 0 ∧ y % 3 ≠ 0 := by
  have hdy3 : (d * y ^ 2) % 3 = y ^ 2 % 3 := by rw [Int.mul_emod, hd3]; simp
  have hx_3 : x % 3 ≠ 0 := by
    intro h0
    have hxsq3 : x ^ 2 % 3 = 0 := by rw [sq, Int.mul_emod, h0]; simp
    have hy_3 : y % 3 = 0 := emod_three_eq_zero_of_sq (by omega)
    obtain ⟨u, hu⟩ : ∃ u, x = 3 * u := ⟨x / 3, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, y = 3 * v := ⟨y / 3, by omega⟩
    rw [hu, hv] at heq
    have : 9 * (u ^ 2 - d * v ^ 2) = C := by linear_combination heq
    omega
  have hy_3 : y % 3 ≠ 0 := by
    intro h0
    have hysq3 : y ^ 2 % 3 = 0 := by rw [sq, Int.mul_emod, h0]; simp
    have hdy3' : (d * y ^ 2) % 3 = 0 := by rw [Int.mul_emod, hysq3]; simp
    exact hx_3 (emod_three_eq_zero_of_sq (by omega))
  exact ⟨hx_3, hy_3⟩

/-- Every element of norm $1$ in $\mathbb{Z}[\sqrt{d}]$ (with $d \equiv 10 \pmod{48}$) has
$\mathrm{re} \equiv \pm 1 \pmod{6}$ and $\mathrm{im} \equiv 0 \pmod{6}$. -/
theorem norm_eq_one_mod_six {d : ℤ} (hd48 : d % 48 = 10) {z : ℤ√d} (hz : z.norm = 1) :
    (z.re % 6 = 1 ∨ z.re % 6 = 5) ∧ z.im % 6 = 0 := by
  have heq : z.re ^ 2 - d * z.im ^ 2 = 1 := by
    rw [Zsqrtd.norm_def] at hz; linear_combination hz
  have hx3 := sq_emod_three z.re
  have hy3 := sq_emod_three z.im
  have hdy3 : (d * z.im ^ 2) % 3 = z.im ^ 2 % 3 := by
    rw [Int.mul_emod, show d % 3 = 1 by omega]; simp
  have hy_3 : z.im % 3 = 0 := emod_three_eq_zero_of_sq (by omega)
  have hx_3 : z.re % 3 ≠ 0 := by
    intro h0
    have hsq : z.re ^ 2 % 3 = 0 := by rw [sq, Int.mul_emod, h0]; simp
    omega
  have hx_odd : z.re % 2 = 1 := emod_two_of_sq_sub (by omega) heq
  have hy_even : z.im % 2 = 0 := by
    have hx8 := sq_emod_eight_of_odd hx_odd
    by_contra h
    have hy8 := sq_emod_eight_of_odd (by omega : z.im % 2 = 1)
    have hdy8 : (d * z.im ^ 2) % 8 = 2 := by
      rw [Int.mul_emod, hy8, show d % 8 = 2 by omega]; decide
    omega
  omega

/-- Every element of norm $-1$ in $\mathbb{Z}[\sqrt{d}]$ (with $d \equiv 10 \pmod{48}$) has
$\mathrm{re} \equiv 3 \pmod{6}$ and $\mathrm{im} \equiv \pm 1 \pmod{6}$. -/
theorem norm_eq_neg_one_mod_six {d : ℤ} (hd48 : d % 48 = 10) {z : ℤ√d} (hz : z.norm = -1) :
    z.re % 6 = 3 ∧ (z.im % 6 = 1 ∨ z.im % 6 = 5) := by
  have heq : z.re ^ 2 - d * z.im ^ 2 = -1 := by
    rw [Zsqrtd.norm_def] at hz; linear_combination hz
  have hx3 := sq_emod_three z.re
  have hy3 := sq_emod_three z.im
  have hdy3 : (d * z.im ^ 2) % 3 = z.im ^ 2 % 3 := by
    rw [Int.mul_emod, show d % 3 = 1 by omega]; simp
  have hx_3 : z.re % 3 = 0 := emod_three_eq_zero_of_sq (by omega)
  have hy_3 : z.im % 3 ≠ 0 := by
    intro h0
    have hsq : z.im ^ 2 % 3 = 0 := by rw [sq, Int.mul_emod, h0]; simp
    omega
  have hx_odd : z.re % 2 = 1 := emod_two_of_sq_sub (by omega) heq
  have hy_odd : z.im % 2 = 1 := by
    have hx8 := sq_emod_eight_of_odd hx_odd
    by_contra h
    obtain ⟨v, hv⟩ : ∃ v, z.im = 2 * v := ⟨z.im / 2, by omega⟩
    obtain ⟨qd, hqd⟩ : ∃ q, d = 2 * q := ⟨d / 2, by omega⟩
    have hdv : d * z.im ^ 2 = 8 * (qd * v ^ 2) := by rw [hv, hqd]; ring
    omega
  omega

/-- Every element of norm $6$ in $\mathbb{Z}[\sqrt{d}]$ (with $d \equiv 10 \pmod{48}$) has
$\mathrm{re} \equiv \pm 4 \pmod{12}$ and $\mathrm{im} \equiv \pm 1 \pmod{6}$. -/
theorem norm_eq_six_mod {d : ℤ} (hd48 : d % 48 = 10) {z : ℤ√d} (hz : z.norm = 6) :
    (z.re % 12 = 4 ∨ z.re % 12 = 8) ∧ (z.im % 6 = 1 ∨ z.im % 6 = 5) := by
  have heq : z.re ^ 2 - d * z.im ^ 2 = 6 := by
    rw [Zsqrtd.norm_def] at hz; linear_combination hz
  have hx_even : z.re % 2 = 0 := emod_two_of_sq_sub (by omega) heq
  have hy_odd : z.im % 2 = 1 := im_odd_of_sq_sub_two_mod_four heq hx_even (by omega)
  have hdy16 : (d * z.im ^ 2) % 16 = 10 := by
    rw [mul_odd_sq_emod_sixteen (by omega) hy_odd]; omega
  have hx4 : z.re % 4 = 0 := by
    have h : z.re % 4 = 0 ∨ z.re % 4 = 2 := by omega
    rcases h with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, z.re = 4 * u + 2 := ⟨z.re / 4, by omega⟩
      have hsq16 : z.re ^ 2 = 16 * (u ^ 2 + u) + 4 := by rw [hu]; ring
      omega
  obtain ⟨hx_3, hy_3⟩ := not_three_dvd_of_sq_sub_pm_six (by omega) heq (Or.inl rfl)
  omega

/-- Every element of norm $-6$ in $\mathbb{Z}[\sqrt{d}]$ (with $d \equiv 10 \pmod{48}$) has
$\mathrm{re} \equiv \pm 2 \pmod{12}$ and $\mathrm{im} \equiv \pm 1 \pmod{6}$. -/
theorem norm_eq_neg_six_mod {d : ℤ} (hd48 : d % 48 = 10) {z : ℤ√d} (hz : z.norm = -6) :
    (z.re % 12 = 2 ∨ z.re % 12 = 10) ∧ (z.im % 6 = 1 ∨ z.im % 6 = 5) := by
  have heq : z.re ^ 2 - d * z.im ^ 2 = -6 := by
    rw [Zsqrtd.norm_def] at hz; linear_combination hz
  have hx_even : z.re % 2 = 0 := emod_two_of_sq_sub (by omega) heq
  have hy_odd : z.im % 2 = 1 := im_odd_of_sq_sub_two_mod_four heq hx_even (by omega)
  have hdy16 : (d * z.im ^ 2) % 16 = 10 := by
    rw [mul_odd_sq_emod_sixteen (by omega) hy_odd]; omega
  have hx4 : z.re % 4 = 2 := by
    have h : z.re % 4 = 0 ∨ z.re % 4 = 2 := by omega
    rcases h with h | h
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, z.re = 4 * u := ⟨z.re / 4, by omega⟩
      have hsq16 : z.re ^ 2 = 16 * u ^ 2 := by rw [hu]; ring
      omega
    · exact h
  obtain ⟨hx_3, hy_3⟩ := not_three_dvd_of_sq_sub_pm_six (by omega) heq (Or.inr rfl)
  omega

private lemma exists_unit_mod_twelve {d : ℤ} (hd48 : d % 48 = 10)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    ∃ U V : ℤ, 2 ≤ U ∧ 1 ≤ V ∧ U ^ 2 - d * V ^ 2 = 1 ∧ U % 12 = 1 ∧ V % 12 = 0 := by
  have hd_pos : 0 < d := pos_of_exists_pell_neg_one hneg1
  rcases hneg1 with ⟨x, y, hxy⟩
  let x₁ : ℤ := |x|
  let y₁ : ℤ := |y|
  have h1 : x₁ ^ 2 - d * y₁ ^ 2 = -1 := by simpa [x₁, y₁, sq_abs] using hxy
  have hy1_pos : 1 ≤ y₁ := by
    have : y₁ ≠ 0 := fun h ↦ by simp [h] at h1; nlinarith [sq_nonneg x₁]
    have : 0 ≤ y₁ := abs_nonneg y
    omega
  have hx1_pos : 1 ≤ x₁ := by
    have : d ≥ 10 := by omega
    have : 0 ≤ x₁ := abs_nonneg x
    nlinarith
  let u : ℤ := x₁ ^ 2 + d * y₁ ^ 2
  let v : ℤ := 2 * x₁ * y₁
  have huv : u ^ 2 - d * v ^ 2 = 1 := by
    dsimp only [u, v]; linear_combination (x₁ ^ 2 - d * y₁ ^ 2 - 1) * h1
  have hu_ge : 2 ≤ u := by dsimp only [u]; nlinarith
  have hv_ge : 1 ≤ v := by dsimp only [v]; nlinarith
  have huv_mod := norm_eq_one_mod_six hd48 (z := (⟨u, v⟩ : ℤ√d))
    (by rw [Zsqrtd.norm_def]; linear_combination huv)
  let U : ℤ := u ^ 2 + d * v ^ 2
  let V : ℤ := 2 * u * v
  have hUV : U ^ 2 - d * V ^ 2 = 1 := by
    dsimp only [U, V]; linear_combination (u ^ 2 - d * v ^ 2 + 1) * huv
  have hU_ge : 2 ≤ U := by dsimp only [U]; nlinarith
  have hV_ge : 1 ≤ V := by dsimp only [V]; nlinarith
  have hv6 : v % 6 = 0 := huv_mod.2
  obtain ⟨t, ht⟩ : ∃ t, v = 6 * t := ⟨v / 6, by omega⟩
  have hV12 : V % 12 = 0 := by
    have : V = 12 * (u * t) := by dsimp only [V]; rw [ht]; ring
    omega
  have hU12 : U % 12 = 1 := by
    have hu6 : u % 6 = 1 ∨ u % 6 = 5 := huv_mod.1
    have hdv12 : d * v ^ 2 = 12 * (3 * d * t ^ 2) := by rw [ht]; ring
    have hu12 : u % 12 = 1 ∨ u % 12 = 5 ∨ u % 12 = 7 ∨ u % 12 = 11 := by omega
    have husq : u ^ 2 % 12 = (u % 12 * (u % 12)) % 12 := by
      rw [sq]; exact Int.mul_emod u u 12
    rcases hu12 with hu12 | hu12 | hu12 | hu12 <;> rw [hu12] at husq <;>
      dsimp only [U] <;> omega
  exact ⟨U, V, hU_ge, hV_ge, hUV, hU12, hV12⟩

private lemma genPell_mod_twelve {d C : ℤ} {a : Pell.Solution₁ d}
    (ha_x : a.x % 12 = 1) (ha_y : a.y % 12 = 0)
    (s₀ : PaperLib.NumberTheory.Pell.GenSolution d C) :
    ∀ n : ℕ, (a ^ n • s₀).x % 12 = s₀.x % 12 ∧ (a ^ n • s₀).y % 12 = s₀.y % 12
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ihx, ihy⟩ := genPell_mod_twelve ha_x ha_y s₀ n
    obtain ⟨qa, hqa⟩ : ∃ qa, a.x = 12 * qa + 1 := ⟨a.x / 12, by omega⟩
    obtain ⟨qb, hqb⟩ : ∃ qb, a.y = 12 * qb := ⟨a.y / 12, by omega⟩
    have hx := PaperLib.NumberTheory.Pell.GenSolution.x_pow_smul_succ a s₀ n
    have hy := PaperLib.NumberTheory.Pell.GenSolution.y_pow_smul_succ a s₀ n
    set X := (a ^ n • s₀).x
    set Y := (a ^ n • s₀).y
    have hx' : a.x * X + d * a.y * Y = 12 * (qa * X + d * qb * Y) + X := by
      rw [hqa, hqb]; ring
    have hy' : a.y * X + a.x * Y = 12 * (qb * X + qa * Y) + Y := by
      rw [hqa, hqb]; ring
    exact ⟨by omega, by omega⟩

private lemma infinite_genPell_orbit {d C x₀ y₀ : ℤ} (hd48 : d % 48 = 10)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀) (hsol : x₀ ^ 2 - d * y₀ ^ 2 = C) :
    {z : ℤ√d | z.norm = C ∧ z.re % 12 = x₀ % 12 ∧ z.im % 12 = y₀ % 12}.Infinite := by
  have hd_pos : 0 < d := pos_of_exists_pell_neg_one hneg1
  obtain ⟨U, V, hU_ge, hV_ge, hUV, hU12, hV12⟩ := exists_unit_mod_twelve hd48 hneg1
  let a : Pell.Solution₁ d := Pell.Solution₁.mk U V hUV
  let s₀ : PaperLib.NumberTheory.Pell.GenSolution d C :=
    PaperLib.NumberTheory.Pell.GenSolution.mk x₀ y₀ hsol
  have hmono : StrictMono fun n : ℕ ↦ (a ^ n • s₀).x :=
    PaperLib.NumberTheory.Pell.GenSolution.x_pow_smul_strictMono (by omega)
      (by simpa [a] using (by omega : 1 ≤ U)) (by simpa [a] using hV_ge)
      (by simpa [s₀] using hx₀) (by simpa [s₀] using hy₀)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((a ^ n • s₀ : PaperLib.NumberTheory.Pell.GenSolution d C) : ℤ√d))
    ?_ ?_
  · intro m n hmn
    exact hmono.injective (congrArg Zsqrtd.re hmn)
  · intro n
    have hmod := genPell_mod_twelve (a := a) (by simpa [a] using hU12)
      (by simpa [a] using hV12) s₀ n
    exact ⟨(a ^ n • s₀).norm_eq, hmod.1, hmod.2⟩

private lemma infinite_neg_re {d : ℤ} {P : ℤ√d → Prop} (h : {z : ℤ√d | P z}.Infinite) :
    {z : ℤ√d | P ⟨-z.re, z.im⟩}.Infinite := by
  have := h.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun z : {z : ℤ√d | P z} ↦ (⟨-z.val.re, z.val.im⟩ : ℤ√d)) ?_ ?_
  · intro a b hab
    have hab' : (⟨-a.val.re, a.val.im⟩ : ℤ√d) = ⟨-b.val.re, b.val.im⟩ := hab
    apply Subtype.ext
    apply Zsqrtd.ext
    · have := congrArg Zsqrtd.re hab'; dsimp at this; omega
    · have := congrArg Zsqrtd.im hab'; exact this
  · intro z
    have hz : (⟨-(-z.val.re), z.val.im⟩ : ℤ√d) = z.val := by ext <;> simp
    change P ⟨-(-z.val.re), z.val.im⟩
    rw [hz]
    exact z.property

private lemma infinite_neg_im {d : ℤ} {P : ℤ√d → Prop} (h : {z : ℤ√d | P z}.Infinite) :
    {z : ℤ√d | P ⟨z.re, -z.im⟩}.Infinite := by
  have := h.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun z : {z : ℤ√d | P z} ↦ (⟨z.val.re, -z.val.im⟩ : ℤ√d)) ?_ ?_
  · intro a b hab
    have hab' : (⟨a.val.re, -a.val.im⟩ : ℤ√d) = ⟨b.val.re, -b.val.im⟩ := hab
    apply Subtype.ext
    apply Zsqrtd.ext
    · have := congrArg Zsqrtd.re hab'; exact this
    · have := congrArg Zsqrtd.im hab'; dsimp at this; omega
  · intro z
    have hz : (⟨z.val.re, -(-z.val.im)⟩ : ℤ√d) = z.val := by ext <;> simp
    change P ⟨z.val.re, -(-z.val.im)⟩
    rw [hz]
    exact z.property

/-- There exist infinitely many elements of norm $1$ in $\mathbb{Z}[\sqrt{d}]$ with
$\mathrm{re} \equiv 1 \pmod{6}$ and $\mathrm{im} \equiv 0 \pmod{6}$. -/
theorem infinite_norm_eq_one_mod_six {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {z : ℤ√d | z.norm = 1 ∧ z.re % 6 = 1 ∧ z.im % 6 = 0}.Infinite := by
  have hd48 := emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  obtain ⟨U, V, hU_ge, hV_ge, hUV, hU12, hV12⟩ := exists_unit_mod_twelve hd48 hneg1
  refine (infinite_genPell_orbit hd48 hneg1 (by omega : 1 ≤ U) hV_ge hUV).mono ?_
  rintro z ⟨hn, hre, him⟩
  exact ⟨hn, by omega, by omega⟩

/-- There exist infinitely many elements of norm $1$ in $\mathbb{Z}[\sqrt{d}]$ with
$\mathrm{re} \equiv 1 \pmod{4}$ and $\mathrm{im} \equiv 0 \pmod{4}$. -/
theorem infinite_norm_eq_one_mod_four {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {z : ℤ√d | z.norm = 1 ∧ z.re % 4 = 1 ∧ z.im % 4 = 0}.Infinite := by
  have hd48 := emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  obtain ⟨U, V, hU_ge, hV_ge, hUV, hU12, hV12⟩ := exists_unit_mod_twelve hd48 hneg1
  refine (infinite_genPell_orbit hd48 hneg1 (by omega : 1 ≤ U) hV_ge hUV).mono ?_
  rintro z ⟨hn, hre, him⟩
  exact ⟨hn, by omega, by omega⟩

private lemma infinite_genPell_sign_class {d C x₀ y₀ m₁ m₂ s₁ s₂ : ℤ}
    (hd48 : d % 48 = 10)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (h0 : x₀ ^ 2 - d * y₀ ^ 2 = C) (hm₁ : m₁ ∣ 12) (hm₂ : m₂ ∣ 12)
    (hs₁ : x₀ % m₁ = s₁ ∨ (-x₀) % m₁ = s₁)
    (hs₂ : y₀ % m₂ = s₂ ∨ (-y₀) % m₂ = s₂) :
    {z : ℤ√d | z.norm = C ∧ z.re % m₁ = s₁ ∧ z.im % m₂ = s₂}.Infinite := by
  have horb := infinite_genPell_orbit hd48 hneg1 hx₀ hy₀ h0
  have hfix1 :
      {z : ℤ√d | z.norm = C ∧ z.re % m₁ = s₁ ∧ z.im % 12 = y₀ % 12}.Infinite := by
    rcases hs₁ with hs₁ | hs₁
    · refine horb.mono ?_
      rintro z ⟨hn, hre, him⟩
      exact ⟨hn,
        by rw [← Int.emod_emod_of_dvd z.re hm₁, hre, Int.emod_emod_of_dvd x₀ hm₁, hs₁],
        him⟩
    · refine (infinite_neg_re horb).mono ?_
      rintro z ⟨hn, hre, him⟩
      dsimp at hn hre him
      refine ⟨?_, ?_, him⟩
      · rw [Zsqrtd.norm_def] at hn ⊢; dsimp at hn; linear_combination hn
      · have hmod := Int.emod_emod_of_dvd (-z.re) hm₁
        rw [hre, Int.emod_emod_of_dvd x₀ hm₁] at hmod
        have hneg : (-(-z.re)) % m₁ = (-x₀) % m₁ := (Int.ModEq.neg hmod).symm
        rwa [neg_neg, hs₁] at hneg
  rcases hs₂ with hs₂ | hs₂
  · refine hfix1.mono ?_
    rintro z ⟨hn, hre, him⟩
    exact ⟨hn, hre,
      by rw [← Int.emod_emod_of_dvd z.im hm₂, him, Int.emod_emod_of_dvd y₀ hm₂, hs₂]⟩
  · refine (infinite_neg_im hfix1).mono ?_
    rintro z ⟨hn, hre, him⟩
    dsimp at hn hre him
    refine ⟨?_, hre, ?_⟩
    · rw [Zsqrtd.norm_def] at hn ⊢; dsimp at hn; linear_combination hn
    · have hmod := Int.emod_emod_of_dvd (-z.im) hm₂
      rw [him, Int.emod_emod_of_dvd y₀ hm₂] at hmod
      have hneg : (-(-z.im)) % m₂ = (-y₀) % m₂ := (Int.ModEq.neg hmod).symm
      rwa [neg_neg, hs₂] at hneg

/-- There exist infinitely many elements of norm $-1$ in $\mathbb{Z}[\sqrt{d}]$ with
$\mathrm{re} \equiv 3 \pmod{6}$ and $\mathrm{im} \equiv 1 \pmod{6}$. -/
theorem infinite_norm_eq_neg_one_mod_six {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {z : ℤ√d | z.norm = -1 ∧ z.re % 6 = 3 ∧ z.im % 6 = 1}.Infinite := by
  have hd48 := emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have hd_pos := pos_of_exists_pell_neg_one hneg1
  rcases hneg1 with ⟨x, y, hxy⟩
  let x₁ : ℤ := |x|
  let y₁ : ℤ := |y|
  have h1 : x₁ ^ 2 - d * y₁ ^ 2 = -1 := by simpa [x₁, y₁, sq_abs] using hxy
  have hy1 : 1 ≤ y₁ := by
    have : y₁ ≠ 0 := fun h ↦ by rw [h] at h1; nlinarith [sq_nonneg x₁]
    have : 0 ≤ y₁ := abs_nonneg y
    omega
  have hx1 : 1 ≤ x₁ := by
    have : 10 ≤ d := by omega
    have : 0 ≤ x₁ := abs_nonneg x
    nlinarith
  have hmod := norm_eq_neg_one_mod_six hd48 (z := (⟨x₁, y₁⟩ : ℤ√d))
    (by rw [Zsqrtd.norm_def]; linear_combination h1)
  have hmod1 : x₁ % 6 = 3 := hmod.1
  have hmod2 : y₁ % 6 = 1 ∨ y₁ % 6 = 5 := hmod.2
  exact infinite_genPell_sign_class hd48 ⟨x, y, hxy⟩ hx1 hy1 h1
    ⟨2, by ring⟩ ⟨2, by ring⟩
    (Or.inl hmod1) (by rcases hmod2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])

/-- For every choice of signs $s_1 \in \{4, 8\}$ and $s_2 \in \{1, 5\}$, there exist infinitely many
elements $z \in \mathbb{Z}[\sqrt{d}]$ of norm $6$ with $\mathrm{re}(z) \equiv s_1 \pmod{12}$ and
$\mathrm{im}(z) \equiv s_2 \pmod{6}$. -/
theorem infinite_norm_eq_six_signs {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    {s₁ s₂ : ℤ} (hs₁ : s₁ = 4 ∨ s₁ = 8) (hs₂ : s₂ = 1 ∨ s₂ = 5) :
    {z : ℤ√d | z.norm = 6 ∧ z.re % 12 = s₁ ∧ z.im % 6 = s₂}.Infinite := by
  have hd48 := emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have hd_pos := pos_of_exists_pell_neg_one hneg1
  rcases h6 with ⟨x, y, hxy⟩
  let x₁ : ℤ := |x|
  let y₁ : ℤ := |y|
  have h1 : x₁ ^ 2 - d * y₁ ^ 2 = 6 := by simpa [x₁, y₁, sq_abs] using hxy
  have hy1 : 1 ≤ y₁ := by
    have : y₁ ≠ 0 := fun h ↦ by
      rw [h] at h1
      have hx1_sq : x₁ ^ 2 = 6 := by linear_combination h1
      have : x₁ % 4 = 0 ∨ x₁ % 4 = 1 ∨ x₁ % 4 = 2 ∨ x₁ % 4 = 3 := by omega
      have hsq : x₁ ^ 2 % 4 = (x₁ % 4 * (x₁ % 4)) % 4 := by
        rw [sq]; exact Int.mul_emod x₁ x₁ 4
      rcases this with t | t | t | t <;> rw [t] at hsq <;> omega
    have : 0 ≤ y₁ := abs_nonneg y
    omega
  have hx1 : 1 ≤ x₁ := by
    have : 10 ≤ d := by omega
    have : 0 ≤ x₁ := abs_nonneg x
    nlinarith
  have hmod := norm_eq_six_mod hd48 (z := (⟨x₁, y₁⟩ : ℤ√d))
    (by rw [Zsqrtd.norm_def]; linear_combination h1)
  have hmod1 : x₁ % 12 = 4 ∨ x₁ % 12 = 8 := hmod.1
  have hmod2 : y₁ % 6 = 1 ∨ y₁ % 6 = 5 := hmod.2
  exact infinite_genPell_sign_class hd48 hneg1 hx1 hy1 h1 ⟨1, by ring⟩ ⟨2, by ring⟩
    (by rcases hmod1 with h | h <;> rcases hs₁ with rfl | rfl <;>
      first | exact Or.inl h | exact Or.inr (by omega))
    (by rcases hmod2 with h | h <;> rcases hs₂ with rfl | rfl <;>
      first | exact Or.inl h | exact Or.inr (by omega))

/-- For every choice of signs $s_1 \in \{2, 10\}$ and $s_2 \in \{1, 5\}$, there exist infinitely
many elements $z \in \mathbb{Z}[\sqrt{d}]$ of norm $-6$ with $\mathrm{re}(z) \equiv s_1 \pmod{12}$
and $\mathrm{im}(z) \equiv s_2 \pmod{6}$. -/
theorem infinite_norm_eq_neg_six_signs {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    {s₁ s₂ : ℤ} (hs₁ : s₁ = 2 ∨ s₁ = 10) (hs₂ : s₂ = 1 ∨ s₂ = 5) :
    {z : ℤ√d | z.norm = -6 ∧ z.re % 12 = s₁ ∧ z.im % 6 = s₂}.Infinite := by
  have hd48 := emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have hd_pos := pos_of_exists_pell_neg_one hneg1
  rcases hneg1 with ⟨x₁, y₁, h₁⟩
  rcases h6 with ⟨x₂, y₂, h₂⟩
  let z₀ : ℤ√d := ⟨x₁, y₁⟩ * ⟨x₂, y₂⟩
  have hz₀ : z₀.norm = -6 := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_def, Zsqrtd.norm_def]
    have h1' : x₁ * x₁ - d * y₁ * y₁ = -1 := by linear_combination h₁
    have h2' : x₂ * x₂ - d * y₂ * y₂ = 6 := by linear_combination h₂
    dsimp; rw [h1', h2']; norm_num
  let x₀ : ℤ := |z₀.re|
  let y₀ : ℤ := |z₀.im|
  have h0 : x₀ ^ 2 - d * y₀ ^ 2 = -6 := by
    rw [Zsqrtd.norm_def] at hz₀
    have : z₀.re ^ 2 - d * z₀.im ^ 2 = -6 := by linear_combination hz₀
    simpa [x₀, y₀, sq_abs] using this
  have hy0 : 1 ≤ y₀ := by
    have : y₀ ≠ 0 := fun h ↦ by rw [h] at h0; nlinarith [sq_nonneg x₀]
    have : 0 ≤ y₀ := abs_nonneg z₀.im
    omega
  have hx0 : 1 ≤ x₀ := by
    have : 10 ≤ d := by omega
    have : 0 ≤ x₀ := abs_nonneg z₀.re
    nlinarith
  have hmod := norm_eq_neg_six_mod hd48 (z := (⟨x₀, y₀⟩ : ℤ√d))
    (by rw [Zsqrtd.norm_def]; linear_combination h0)
  have hmod1 : x₀ % 12 = 2 ∨ x₀ % 12 = 10 := hmod.1
  have hmod2 : y₀ % 6 = 1 ∨ y₀ % 6 = 5 := hmod.2
  exact infinite_genPell_sign_class hd48 ⟨x₁, y₁, h₁⟩ hx0 hy0 h0
    ⟨1, by ring⟩ ⟨2, by ring⟩
    (by rcases hmod1 with h | h <;> rcases hs₁ with rfl | rfl <;>
      first | exact Or.inl h | exact Or.inr (by omega))
    (by rcases hmod2 with h | h <;> rcases hs₂ with rfl | rfl <;>
      first | exact Or.inl h | exact Or.inr (by omega))

/-! ### Five residue classes of Chakraborty, Gupta, and Hoque (2023, Theorem 1.1) -/

private lemma exists_r_b_of_unit_norm {d : ℤ} {a c n : ℤ√d}
    (hnorm : a.norm = 1 ∨ a.norm = -1)
    (hre : (c.re - a.re) % 2 = 0) (him : (c.im - a.im) % 2 = 0) :
    ∃ r b : ℤ√d, a + 2 * r = c ∧ a * b + n = r ^ 2 := by
  let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
  have hcr : a + 2 * r = c := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, r]
      omega
    · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, r]
      omega
  rcases hnorm with h1 | hm1
  · refine ⟨r, (r ^ 2 - n) * star a, hcr, ?_⟩
    have hmul : a * star a = 1 := by
      apply Zsqrtd.ext
      · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one]
        rw [Zsqrtd.norm_def] at h1; linear_combination h1
      · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_one]; ring
    calc a * ((r ^ 2 - n) * star a) + n
      _ = (a * star a) * (r ^ 2 - n) + n := by ring
      _ = 1 * (r ^ 2 - n) + n := by rw [hmul]
      _ = r ^ 2 := by ring
  · refine ⟨r, -((r ^ 2 - n) * star a), hcr, ?_⟩
    have hmul : a * star a = -1 := by
      apply Zsqrtd.ext
      · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_neg, Zsqrtd.re_one]
        rw [Zsqrtd.norm_def] at hm1; linear_combination hm1
      · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_neg, Zsqrtd.im_one]; ring
    calc a * -((r ^ 2 - n) * star a) + n
      _ = -(a * star a) * (r ^ 2 - n) + n := by ring
      _ = -(-1) * (r ^ 2 - n) + n := by rw [hmul]
      _ = r ^ 2 := by ring

private lemma euler_of_unit_factor {d : ℤ} (hd4 : d % 4 = 2)
    {n : ℤ√d} {U A : Set (ℤ√d)} (hU : U.Infinite) (hA : A.Infinite)
    (hU_unit : ∀ u ∈ U, u.norm = 1 ∨ u.norm = -1)
    (hA_unit : ∀ a ∈ A, a.norm = 1 ∨ a.norm = -1)
    (hpar : ∀ u ∈ U, ∀ a ∈ A,
      let v : ℤ√d := if u.norm = 1 then star u else -star u
      ((3 * u + v * n).re % 2 = 0 ∧ (3 * u + v * n).im % 2 = 0) ∧
      (((3 * u + v * n).re / 2 - a.re) % 2 = 0 ∧ ((3 * u + v * n).im / 2 - a.im) % 2 = 0)) :
    {S : Finset (ℤ√d) | PaperLib.Finset.IsRingDiophantineTuple S n 4}.Infinite := by
  have := PaperLib.Zsqrtd.isDomain_of_not_isSquare (not_isSquare_of_emod_four_eq_two hd4)
  obtain ⟨u, huU, _, h1, h2⟩ :=
    PaperLib.Finset.exists_eulerFactor_of_infinite
      (μ := (3 : ℤ√d)) (lam := 1) (q := n) (n := n) (by norm_num) hU
  let v : ℤ√d := if u.norm = 1 then star u else -star u
  have huv : u * v = 1 := by
    rcases hU_unit u huU with h | h
    · simp only [v, h, ↓reduceIte]
      apply Zsqrtd.ext
      · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one]
        rw [Zsqrtd.norm_def] at h; linear_combination h
      · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_one]; ring
    · have hne : u.norm ≠ 1 := by omega
      simp only [v, hne, ↓reduceIte]
      apply Zsqrtd.ext
      · rw [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_star, Zsqrtd.im_neg, Zsqrtd.im_star,
          Zsqrtd.re_one]
        rw [Zsqrtd.norm_def] at h; linear_combination -h
      · rw [Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.re_star, Zsqrtd.im_neg, Zsqrtd.im_star,
          Zsqrtd.im_one]; ring
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  have hp0 : (3 * u + v * n).re % 2 = 0 ∧ (3 * u + v * n).im % 2 = 0 := (hpar u huU a₀ ha₀).1
  let c : ℤ√d := ⟨(3 * u + v * n).re / 2, (3 * u + v * n).im / 2⟩
  let α : ℤ√d := ⟨(3 * u - v * n).re / 2, (3 * u - v * n).im / 2⟩
  have h2c : 2 * c = 3 * u + v * n := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, c]; omega
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, c]; omega
  have h2α : 2 * α = 3 * u - v * n := by
    have hre : (3 * u - v * n).re % 2 = 0 := by
      have := hp0.1; simp only [Zsqrtd.re_add, Zsqrtd.re_sub] at this ⊢; omega
    have him : (3 * u - v * n).im % 2 = 0 := by
      have := hp0.2; simp only [Zsqrtd.im_add, Zsqrtd.im_sub] at this ⊢; omega
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, α]; omega
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, α]; omega
  have h3n : 3 * n = (c + α) * (c - α) := by
    have h4 : 4 * (3 * n) = 4 * ((c + α) * (c - α)) := by
      calc 4 * (3 * n)
        _ = 4 * (3 * (u * v) * n) := by rw [huv, mul_one]
        _ = (3 * u + v * n) ^ 2 - (3 * u - v * n) ^ 2 := by ring
        _ = (2 * c) ^ 2 - (2 * α) ^ 2 := by rw [← h2c, ← h2α]
        _ = 4 * ((c + α) * (c - α)) := by ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ√d) ≠ 0) h4
  obtain ⟨hc, hc2⟩ := PaperLib.Finset.ne_zero_and_sq_ne_four_mul_of_eulerFactor huv h2c h1 h2
  refine PaperLib.Finset.infinite_isRingDiophantineTuple_four_of_euler h3n hc hc2 hA fun a ha ↦ ?_
  have hpa : (c.re - a.re) % 2 = 0 ∧ (c.im - a.im) % 2 = 0 := (hpar u huU a ha).2
  exact exists_r_b_of_unit_norm (hA_unit a ha) hpa.1 hpa.2

/-- Infinitely many $D(4m + 1, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_mod_four_one_zero {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    (m k : ℤ) :
    {S : Finset (ℤ√d) |
      PaperLib.Finset.IsRingDiophantineTuple S ⟨4 * m + 1, 4 * k⟩ 4}.Infinite := by
  refine euler_of_unit_factor hd4
    (infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6)
    (infinite_norm_eq_one_mod_six hd4 hneg1 h6)
    (fun _ hu ↦ Or.inr hu.1) (fun _ ha ↦ Or.inl ha.1) fun u hu a ha ↦ ?_
  rcases hu with ⟨hu_n, hu_r, hu_i⟩
  rcases ha with ⟨_, ha_r, ha_i⟩
  have hne : u.norm ≠ 1 := by omega
  simp only [hne, ↓reduceIte, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
    mul_zero, zero_mul, add_zero, neg_neg]
  have hre4 : 3 * u.re + (-u.re * (4 * m + 1) + d * u.im * (4 * k)) =
      2 * u.re + 4 * (d * u.im * k - u.re * m) := by ring
  have him4 : 3 * u.im + (-u.re * (4 * k) + u.im * (4 * m + 1)) =
      4 * (u.im + u.im * m - u.re * k) := by ring
  omega

/-- Infinitely many $D(4m + 1, 4k + 2)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_mod_four_one_two {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    (m k : ℤ) :
    {S : Finset (ℤ√d) |
      PaperLib.Finset.IsRingDiophantineTuple S ⟨4 * m + 1, 4 * k + 2⟩ 4}.Infinite := by
  refine euler_of_unit_factor hd4
    (infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6)
    (infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6)
    (fun _ hu ↦ Or.inr hu.1) (fun _ ha ↦ Or.inr ha.1) fun u hu a ha ↦ ?_
  rcases hu with ⟨hu_n, hu_r, hu_i⟩
  rcases ha with ⟨_, ha_r, ha_i⟩
  have hne : u.norm ≠ 1 := by omega
  simp only [hne, ↓reduceIte, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
    mul_zero, zero_mul, add_zero, neg_neg]
  obtain ⟨qd, hqd⟩ : ∃ qd, d = 4 * qd + 2 := ⟨d / 4, by omega⟩
  have hre4 : 3 * u.re + (-u.re * (4 * m + 1) + d * u.im * (4 * k + 2)) =
      2 * u.re + 4 * (-u.re * m + (4 * qd + 2) * u.im * k + 2 * qd * u.im + u.im) := by
    linear_combination (u.im * (4 * k + 2)) * hqd
  have him4 : 3 * u.im + (-u.re * (4 * k + 2) + u.im * (4 * m + 1)) =
      -2 * u.re + 4 * (u.im + u.im * m - u.re * k) := by ring
  omega

/-- Infinitely many $D(4m + 3, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_mod_four_three_zero {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    (m k : ℤ) :
    {S : Finset (ℤ√d) |
      PaperLib.Finset.IsRingDiophantineTuple S ⟨4 * m + 3, 4 * k⟩ 4}.Infinite := by
  refine euler_of_unit_factor hd4
    (infinite_norm_eq_one_mod_four hd4 hneg1 h6)
    (infinite_norm_eq_one_mod_six hd4 hneg1 h6)
    (fun _ hu ↦ Or.inl hu.1) (fun _ ha ↦ Or.inl ha.1) fun u hu a ha ↦ ?_
  rcases hu with ⟨hu_n, hu_r, hu_i⟩
  rcases ha with ⟨_, ha_r, ha_i⟩
  simp only [hu_n, ↓reduceIte, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul, add_zero]
  obtain ⟨qu, hqu⟩ : ∃ qu, u.re = 4 * qu + 1 := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ qv, u.im = 4 * qv := ⟨u.im / 4, by omega⟩
  have hre4 : 3 * u.re + (u.re * (4 * m + 3) + d * -u.im * (4 * k)) =
      4 * (6 * qu + (4 * qu + 1) * m - 4 * d * qv * k + 1) + 2 := by rw [hqu, hqv]; ring
  have him4 : 3 * u.im + (u.re * (4 * k) + -u.im * (4 * m + 3)) =
      4 * ((4 * qu + 1) * k - qv * (4 * m)) := by rw [hqu, hqv]; ring
  omega

/-- Infinitely many $D(4m + 3, 4k + 2)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_mod_four_three_two {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    (m k : ℤ) :
    {S : Finset (ℤ√d) |
      PaperLib.Finset.IsRingDiophantineTuple S ⟨4 * m + 3, 4 * k + 2⟩ 4}.Infinite := by
  refine euler_of_unit_factor hd4
    (infinite_norm_eq_one_mod_four hd4 hneg1 h6)
    (infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6)
    (fun _ hu ↦ Or.inl hu.1) (fun _ ha ↦ Or.inr ha.1) fun u hu a ha ↦ ?_
  rcases hu with ⟨hu_n, hu_r, hu_i⟩
  rcases ha with ⟨_, ha_r, ha_i⟩
  simp only [hu_n, ↓reduceIte, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul, add_zero]
  obtain ⟨qu, hqu⟩ : ∃ qu, u.re = 4 * qu + 1 := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ qv, u.im = 4 * qv := ⟨u.im / 4, by omega⟩
  have hre4 : 3 * u.re + (u.re * (4 * m + 3) + d * -u.im * (4 * k + 2)) =
      4 * (6 * qu + (4 * qu + 1) * m - d * qv * (4 * k + 2) + 1) + 2 := by rw [hqu, hqv]; ring
  have him4 : 3 * u.im + (u.re * (4 * k + 2) + -u.im * (4 * m + 3)) =
      4 * ((4 * qu + 1) * k + 2 * qu - qv * (4 * m)) + 2 := by rw [hqu, hqv]; ring
  omega

/-- Infinitely many $D(4m + 2, 4k + 2)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_mod_four_two_two {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    (m k : ℤ) :
    {S : Finset (ℤ√d) |
      PaperLib.Finset.IsRingDiophantineTuple S ⟨4 * m + 2, 4 * k + 2⟩ 4}.Infinite := by
  have := PaperLib.Zsqrtd.isDomain_of_not_isSquare (not_isSquare_of_emod_four_eq_two hd4)
  let n : ℤ√d := ⟨4 * m + 2, 4 * k + 2⟩
  let q : ℤ√d := ⟨2 * m + 1, 2 * k + 1⟩
  have hnq : n = 2 * q := by
    apply Zsqrtd.ext <;> simp [n, q] <;> ring
  have hU : {u : ℤ√d | u.norm = 6 ∧ u.re % 12 = 4 ∧ u.im % 6 = 5}.Infinite :=
    infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl)
  obtain ⟨u, huU, _, h1, h2⟩ :=
    PaperLib.Finset.exists_eulerFactor_of_infinite
      (μ := (1 : ℤ√d)) (lam := 6) (q := q) (n := n) one_ne_zero hU
  rcases huU with ⟨hu_n, hu_r, hu_i⟩
  have huv : u * star u = 6 := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat]
      rw [Zsqrtd.norm_def] at hu_n; linear_combination hu_n
    · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_ofNat]; ring
  obtain ⟨qu, hqu⟩ : ∃ qu, u.re = 4 * qu := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ qv, u.im = 2 * qv + 1 := ⟨u.im / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ qd, d = 4 * qd + 2 := ⟨d / 4, by omega⟩
  have hre_sum : (u + star u * q).re =
      4 * (qu + qu * (2 * m + 1) - qd * (2 * qv + 1) * (2 * k + 1) -
        2 * qv * k - qv - k - 1) + 2 := by
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, q]
    rw [hqu, hqv]
    linear_combination (-(2 * qv + 1) * (2 * k + 1)) * hqd
  have him_sum : (u + star u * q).im =
      4 * (qu * (2 * k + 1) - qv * m) - 2 * m := by
    simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, q]
    rw [hqu, hqv]; ring
  let c : ℤ√d := ⟨(u + star u * q).re / 2, (u + star u * q).im / 2⟩
  let α : ℤ√d := ⟨(u - star u * q).re / 2, (u - star u * q).im / 2⟩
  have h2c : 2 * c = 1 * u + star u * q := by
    apply Zsqrtd.ext
    · simp only [one_mul, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, c]; omega
    · simp only [one_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, c]; omega
  have h2α : 2 * α = u - star u * q := by
    have hre' : (u - star u * q).re % 2 = 0 := by
      have : (u + star u * q).re % 2 = 0 := by omega
      simp only [Zsqrtd.re_add, Zsqrtd.re_sub] at this ⊢; omega
    have him' : (u - star u * q).im % 2 = 0 := by
      have : (u + star u * q).im % 2 = 0 := by omega
      simp only [Zsqrtd.im_add, Zsqrtd.im_sub] at this ⊢; omega
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, α]; omega
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, α]; omega
  have h3n : 3 * n = (c + α) * (c - α) := by
    have h4 : 4 * (3 * n) = 4 * ((c + α) * (c - α)) := by
      calc 4 * (3 * n)
        _ = 4 * (6 * q) := by rw [hnq]; ring
        _ = 4 * ((u * star u) * q) := by rw [huv]
        _ = (1 * u + star u * q) ^ 2 - (u - star u * q) ^ 2 := by ring
        _ = (2 * c) ^ 2 - (2 * α) ^ 2 := by rw [← h2c, ← h2α]
        _ = 4 * ((c + α) * (c - α)) := by ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ√d) ≠ 0) h4
  obtain ⟨hc, hc2⟩ := PaperLib.Finset.ne_zero_and_sq_ne_four_mul_of_eulerFactor huv h2c h1 h2
  have hcre : c.re % 2 = 1 := by change (u + star u * q).re / 2 % 2 = 1; omega
  have hcim : c.im % 2 = m % 2 := by change (u + star u * q).im / 2 % 2 = m % 2; omega
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
  · refine PaperLib.Finset.infinite_isRingDiophantineTuple_four_of_euler h3n hc hc2
      (infinite_norm_eq_one_mod_six hd4 hneg1 h6) fun a ha ↦ ?_
    rcases ha with ⟨ha_n, ha_r, ha_i⟩
    exact exists_r_b_of_unit_norm (Or.inl ha_n) (by omega) (by omega)
  · refine PaperLib.Finset.infinite_isRingDiophantineTuple_four_of_euler h3n hc hc2
      (infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6) fun a ha ↦ ?_
    rcases ha with ⟨ha_n, ha_r, ha_i⟩
    exact exists_r_b_of_unit_norm (Or.inr ha_n) (by omega) (by omega)

/-- **Five-class existence theorem** (Chakraborty, Gupta, and Hoque, 2023, Theorem 1.1): if
$d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are solvable in integers,
then for all $m, k \in \mathbb{Z}$ and every $n$ in the five residue classes
$(4m + 1, 4k)$, $(4m + 1, 4k + 2)$, $(4m + 3, 4k)$, $(4m + 3, 4k + 2)$, and $(4m + 2, 4k + 2)$,
there exist infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_five_classes {d : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (h6 : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)
    {n : ℤ√d} (hn : ∃ m k : ℤ,
      n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 2, 4 * k + 2⟩) :
    {S : Finset (ℤ√d) | PaperLib.Finset.IsRingDiophantineTuple S n 4}.Infinite := by
  rcases hn with ⟨m, k, rfl | rfl | rfl | rfl | rfl⟩
  · exact infinite_isRingDiophantineTuple_four_of_mod_four_one_zero hd4 hneg1 h6 m k
  · exact infinite_isRingDiophantineTuple_four_of_mod_four_one_two hd4 hneg1 h6 m k
  · exact infinite_isRingDiophantineTuple_four_of_mod_four_three_zero hd4 hneg1 h6 m k
  · exact infinite_isRingDiophantineTuple_four_of_mod_four_three_two hd4 hneg1 h6 m k
  · exact infinite_isRingDiophantineTuple_four_of_mod_four_two_two hd4 hneg1 h6 m k

end PaperLib.Zsqrtd
