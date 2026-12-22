module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Padics.PadicIntegers

import PaperLib.NumberTheory.Padics.ValuationTree
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# $p$-adic Valuation Trees of Integer Polynomials and Root Criteria

This module formalizes $p$-adic valuation trees over $\mathbb{Z}$ for integer-valued arithmetic
functions $f : \mathbb{Z} \to \mathbb{Z}$ and proves the Medina--Moll--Rowland $p$-adic root
criterion for integer polynomials $Q \in \mathbb{Z}[X]$: at any prime $p$, the total vertex set of
the $p$-adic valuation tree of $x \mapsto Q(x)$ is infinite if and only if $Q$ possesses a root in
the ring $\mathbb{Z}_p$ of $p$-adic integers (equivalently, $Q(x) \equiv 0 \pmod{p^N}$ is solvable
in $\mathbb{Z}$ for every $N \in \mathbb{N}$).

## Main declarations

- `Padic.IsIntTerminalClass`, `Padic.intTreeVertices`, `Padic.nonterminalIntVertices`,
  `Padic.totalIntTreeVertices`: terminal integer congruence classes modulo $p^\ell$, canonical
  level-$\ell$ tree vertices in $\{0, \dots, p^\ell - 1\}$, nonterminal vertices, and the total
  vertex set in $\mathbb{N} \times \mathbb{Z}$.
- `Padic.isIntTerminalClass_of_padicValInt_lt`, `Padic.finite_intTreeVertices`,
  `Padic.infinite_totalIntTreeVertices_iff_forall_nonempty`,
  `Padic.infinite_totalIntTreeVertices_iff_forall_nonterminal_nonempty`,
  `Padic.finite_totalIntTreeVertices_iff_exists_eq_empty`,
  `Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty`: bounded-valuation
  termination criterion, levelwise finiteness, and total finiteness/infinitude equivalences.
- `Polynomial.exists_aeval_padicInt_eq_zero_iff_forall_exists_pow_dvd`,
  `Polynomial.infinite_totalIntTreeVertices_iff_exists_aeval_eq_zero`,
  `Polynomial.finite_totalIntTreeVertices_iff_forall_aeval_ne_zero`,
  `Polynomial.infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd`: the Medina--Moll--Rowland
  root criterion over $\mathbb{Z}_p$ for arbitrary integer polynomials $Q \in \mathbb{Z}[X]$.
- `Polynomial.infinite_totalIntTreeVertices_X_sq_add_seven`,
  `Polynomial.finite_totalIntTreeVertices_X_sq_add_one`,
  `Polynomial.infinite_totalIntTreeVertices_X_cube_add_one`,
  `Polynomial.finite_totalIntTreeVertices_X_cube_add_two`: concrete examples of infinite and
  finite $2$-adic valuation trees.

## References

* Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley, Vaishavi Sharma, Bianca Thompson,
  *Solving Quadratic and Cubic Diophantine Equations using 2-adic Valuation Trees*,
  arXiv:2105.03352 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Padic

/-! ### Terminal integer congruence classes and integer $p$-adic valuation trees -/

/-- An integer congruence class $r + p^\ell \mathbb{Z}$ is terminal for $f : \mathbb{Z} \to
\mathbb{Z}$ at base $p$ if $f$ is nonvanishing and $v_p(f(x))$ takes a single constant value
$v \in \mathbb{N}$ across all $x \equiv r \pmod{p^\ell}$. -/
def IsIntTerminalClass (f : ℤ → ℤ) (p ℓ : ℕ) (r : ℤ) : Prop :=
  ∃ v : ℕ, ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ ℓ] → f x ≠ 0 ∧ padicValInt p (f x) = v

/-- Unfolding identity for `Padic.IsIntTerminalClass`. -/
theorem isIntTerminalClass_def (f : ℤ → ℤ) (p ℓ : ℕ) (r : ℤ) :
    IsIntTerminalClass f p ℓ r =
      (∃ v : ℕ, ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ ℓ] → f x ≠ 0 ∧ padicValInt p (f x) = v) := by
  rfl

/-- Characterization of `Padic.IsIntTerminalClass` in terms of nonvanishing and constant
`padicValInt`. -/
theorem isIntTerminalClass_iff {f : ℤ → ℤ} {p ℓ : ℕ} {r : ℤ} :
    IsIntTerminalClass f p ℓ r ↔
      ∃ v : ℕ, ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ ℓ] → f x ≠ 0 ∧ padicValInt p (f x) = v := by
  rfl

/-- Terminality of an integer congruence class at level $\ell$ transfers across congruent
representatives modulo $p^\ell$. -/
theorem isIntTerminalClass_of_modEq {f : ℤ → ℤ} {p ℓ : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ) ^ ℓ]) (ht : IsIntTerminalClass f p ℓ a) :
    IsIntTerminalClass f p ℓ b := by
  rcases isIntTerminalClass_iff.mp ht with ⟨v, hv⟩
  exact isIntTerminalClass_iff.mpr ⟨v, fun x hx ↦ hv x (hx.trans h.symm)⟩

/-- Terminality of an integer congruence class at level $\ell$ depends on the representative only
modulo $p^\ell$. -/
theorem isIntTerminalClass_congr {f : ℤ → ℤ} {p ℓ : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ) ^ ℓ]) :
    IsIntTerminalClass f p ℓ a ↔ IsIntTerminalClass f p ℓ b :=
  ⟨isIntTerminalClass_of_modEq h, isIntTerminalClass_of_modEq h.symm⟩

/-- Negation of `Padic.IsIntTerminalClass`: for every candidate valuation $v \in \mathbb{N}$, some
$x \equiv r \pmod{p^\ell}$ either vanishes under $f$ or has $v_p(f(x)) \neq v$. -/
theorem not_isIntTerminalClass_iff {f : ℤ → ℤ} {p ℓ : ℕ} {r : ℤ} :
    ¬ IsIntTerminalClass f p ℓ r ↔
      ∀ v : ℕ, ∃ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ ℓ] ∧ (f x = 0 ∨ padicValInt p (f x) ≠ v) := by
  rw [isIntTerminalClass_iff]
  refine ⟨fun h v ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
  · by_contra! h'
    exact h ⟨v, h'⟩
  · rcases h v with ⟨x, hx, h0 | hne⟩
    · exact (hv x hx).1 h0
    · exact hne (hv x hx).2

/-- For a prime $p$, an integer congruence class modulo $p^\ell$ is terminal if and only if the
extended multiplicity `emultiplicity (p : ℤ) (f x)` takes a single finite constant value
`(v : ENat)` across all $x \equiv r \pmod{p^\ell}$. -/
theorem isIntTerminalClass_iff_emultiplicity {f : ℤ → ℤ} {p ℓ : ℕ} (hp : p.Prime) {r : ℤ} :
    IsIntTerminalClass f p ℓ r ↔
      ∃ v : ℕ, ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ ℓ] → emultiplicity (p : ℤ) (f x) = (v : ENat) := by
  rw [isIntTerminalClass_iff]
  have hp_abs : (p : ℤ).natAbs ≠ 1 := by simpa using hp.ne_one
  refine exists_congr fun v ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hfx, hval⟩
    have hfin : FiniteMultiplicity (p : ℤ) (f x) := Int.finiteMultiplicity_iff.mpr ⟨hp_abs, hfx⟩
    rw [hfin.emultiplicity_eq_multiplicity, ← padicValInt.of_ne_one_ne_zero, hval]
  · intro hem
    have hfin : FiniteMultiplicity (p : ℤ) (f x) :=
      finiteMultiplicity_of_emultiplicity_eq_natCast hem
    refine ⟨(Int.finiteMultiplicity_iff.mp hfin).2, ?_⟩
    rw [padicValInt.of_ne_one_ne_zero]
    exact multiplicity_eq_of_emultiplicity_eq_some hem

/-- Terminality at level $\ell_1$ persists at every finer level $\ell_2 \ge \ell_1$. -/
theorem isIntTerminalClass_of_le {f : ℤ → ℤ} {p ℓ₁ ℓ₂ : ℕ} {r : ℤ} (hℓ : ℓ₁ ≤ ℓ₂)
    (ht : IsIntTerminalClass f p ℓ₁ r) : IsIntTerminalClass f p ℓ₂ r := by
  rcases isIntTerminalClass_iff.mp ht with ⟨v, hv⟩
  exact isIntTerminalClass_iff.mpr ⟨v, fun x hx ↦ hv x (hx.of_dvd (pow_dvd_pow (p : ℤ) hℓ))⟩

/-- If $p$ is prime, $f(r) \neq 0$, $v_p(f(r)) < \ell$, and $f$ is congruent to $f(r)$ modulo
$p^\ell$ on $r + p^\ell \mathbb{Z}$, then $r + p^\ell \mathbb{Z}$ is terminal at level $\ell$. -/
theorem isIntTerminalClass_of_padicValInt_lt {f : ℤ → ℤ} {p ℓ : ℕ} (hp : p.Prime) {r : ℤ}
    (hfr : f r ≠ 0) (hval : padicValInt p (f r) < ℓ)
    (hcong : ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ ℓ] → f x ≡ f r [ZMOD (p : ℤ) ^ ℓ]) :
    IsIntTerminalClass f p ℓ r := by
  let v := padicValInt p (f r)
  refine isIntTerminalClass_iff.mpr ⟨v, fun x hx ↦ ?_⟩
  have hmod : f x ≡ f r [ZMOD (p : ℤ) ^ ℓ] := hcong x hx
  have hdvd_fr : (p : ℤ) ^ v ∣ f r := padicValInt_dvd (f r)
  have hndvd_fr : ¬ ((p : ℤ) ^ (v + 1) ∣ f r) := fun hdvd ↦ by
    rcases (padicValInt_dvd_iff_of_ne_one hp.ne_one (v + 1) (f r)).mp hdvd with h0 | hle
    · exact hfr h0
    · omega
  have hmod_v1 : f x ≡ f r [ZMOD (p : ℤ) ^ (v + 1)] := hmod.of_dvd (pow_dvd_pow (p : ℤ) hval)
  have hmod_v : f x ≡ f r [ZMOD (p : ℤ) ^ v] :=
    hmod.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_of_lt hval))
  have hndvd_fx : ¬ ((p : ℤ) ^ (v + 1) ∣ f x) := fun hdvd ↦
    hndvd_fr ((Int.ModEq.dvd_iff hmod_v1).mp hdvd)
  have hfx_ne : f x ≠ 0 := fun h0 ↦ hndvd_fx (h0 ▸ dvd_zero _)
  have hdvd_fx : (p : ℤ) ^ v ∣ f x :=
    (Int.ModEq.dvd_iff hmod_v.symm).mp hdvd_fr
  have hle : v ≤ padicValInt p (f x) :=
    ((padicValInt_dvd_iff_of_ne_one hp.ne_one v (f x)).mp hdvd_fx).resolve_left hfx_ne
  have hlt : padicValInt p (f x) < v + 1 := lt_of_not_ge fun hge ↦
    hndvd_fx ((padicValInt_dvd_iff_of_ne_one hp.ne_one (v + 1) (f x)).mpr (Or.inr hge))
  exact ⟨hfx_ne, by omega⟩

/-- Canonical integer residue representatives at level $\ell$ in the $p$-adic valuation tree of
$f : \mathbb{Z} \to \mathbb{Z}$, starting from $\{0\}$ at level $0$ and splitting each nonterminal
level-$\ell$ vertex $a$ into $a + j p^\ell$ for $0 \le j < p$. -/
def intTreeVertices (f : ℤ → ℤ) (p : ℕ) : ℕ → Set ℤ
  | 0 => {0}
  | ℓ + 1 => {b : ℤ | ∃ a ∈ intTreeVertices f p ℓ, ¬ IsIntTerminalClass f p ℓ a ∧
      ∃ j : ℕ, j < p ∧ b = a + (j : ℤ) * (p : ℤ) ^ ℓ}

/-- Level $0$ of `Padic.intTreeVertices` is the singleton $\{0\}$. -/
@[simp, grind =] theorem intTreeVertices_zero (f : ℤ → ℤ) (p : ℕ) :
    intTreeVertices f p 0 = {0} := by rfl

/-- Recursive step for `Padic.intTreeVertices` at level $\ell + 1$. -/
theorem intTreeVertices_succ (f : ℤ → ℤ) (p ℓ : ℕ) :
    intTreeVertices f p (ℓ + 1) =
      {b : ℤ | ∃ a ∈ intTreeVertices f p ℓ, ¬ IsIntTerminalClass f p ℓ a ∧
        ∃ j : ℕ, j < p ∧ b = a + (j : ℤ) * (p : ℤ) ^ ℓ} := by rfl

/-- Every vertex in `Padic.intTreeVertices` is nonnegative. -/
theorem nonneg_of_mem_intTreeVertices {f : ℤ → ℤ} {p ℓ : ℕ} {a : ℤ}
    (ha : a ∈ intTreeVertices f p ℓ) : 0 ≤ a := by
  induction ℓ generalizing a with
  | zero => simp_all
  | succ ℓ ih =>
    rcases ha with ⟨a₀, ha₀, _, j, _, rfl⟩
    exact add_nonneg (ih ha₀) (by positivity)

/-- For $p \ge 1$, every level-$\ell$ vertex in `Padic.intTreeVertices` is strictly bounded above
by $p^\ell$. -/
theorem lt_of_mem_intTreeVertices {f : ℤ → ℤ} {p ℓ : ℕ} {a : ℤ} (hp : 1 ≤ p)
    (ha : a ∈ intTreeVertices f p ℓ) : a < (p : ℤ) ^ ℓ := by
  induction ℓ generalizing a with
  | zero =>
    simp only [intTreeVertices_zero, Set.mem_singleton_iff, pow_zero] at ha ⊢
    omega
  | succ ℓ ih =>
    rcases ha with ⟨a₀, ha₀, _, j, hj, rfl⟩
    have hj1 : (j : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast hj
    have hpow_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ ℓ := by positivity
    calc
      a₀ + (j : ℤ) * (p : ℤ) ^ ℓ < (p : ℤ) ^ ℓ + (j : ℤ) * (p : ℤ) ^ ℓ :=
        add_lt_add_of_lt_of_le (ih ha₀) le_rfl
      _ = ((j : ℤ) + 1) * (p : ℤ) ^ ℓ := by ring
      _ ≤ (p : ℤ) * (p : ℤ) ^ ℓ := mul_le_mul_of_nonneg_right hj1 hpow_nonneg
      _ = (p : ℤ) ^ (ℓ + 1) := by ring

/-- Every level $\ell$ of `Padic.intTreeVertices` is a finite set. -/
theorem finite_intTreeVertices (f : ℤ → ℤ) (p ℓ : ℕ) : (intTreeVertices f p ℓ).Finite := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    refine ((ih.prod (Set.finite_lt_nat p)).image
      (fun q : ℤ × ℕ ↦ q.1 + (q.2 : ℤ) * (p : ℤ) ^ ℓ)).subset ?_
    rintro b ⟨a, ha, _, j, hj, rfl⟩
    exact ⟨(a, j), ⟨ha, hj⟩, rfl⟩

/-- The set of nonterminal vertices at level $\ell$ in the integer $p$-adic valuation tree of
$f$. -/
def nonterminalIntVertices (f : ℤ → ℤ) (p ℓ : ℕ) : Set ℤ :=
  {a ∈ intTreeVertices f p ℓ | ¬ IsIntTerminalClass f p ℓ a}

/-- Unfolding identity for `Padic.nonterminalIntVertices`. -/
theorem nonterminalIntVertices_def (f : ℤ → ℤ) (p ℓ : ℕ) :
    nonterminalIntVertices f p ℓ = {a ∈ intTreeVertices f p ℓ | ¬ IsIntTerminalClass f p ℓ a} := by
  rfl

/-- Membership characterization for `Padic.nonterminalIntVertices`. -/
@[simp, grind =] theorem mem_nonterminalIntVertices_iff {f : ℤ → ℤ} {p ℓ : ℕ} {a : ℤ} :
    a ∈ nonterminalIntVertices f p ℓ ↔
      a ∈ intTreeVertices f p ℓ ∧ ¬ IsIntTerminalClass f p ℓ a := by
  rfl

/-- The set of nonterminal vertices at any level $\ell$ is finite. -/
theorem finite_nonterminalIntVertices (f : ℤ → ℤ) (p ℓ : ℕ) :
    (nonterminalIntVertices f p ℓ).Finite :=
  (finite_intTreeVertices f p ℓ).subset fun _ ha ↦ ha.1

/-- For $p \ge 1$, level $\ell + 1$ of `Padic.intTreeVertices` is empty if and only if level $\ell$
has no nonterminal vertices. -/
theorem intTreeVertices_succ_eq_empty_iff {f : ℤ → ℤ} {p ℓ : ℕ} (hp : 1 ≤ p) :
    intTreeVertices f p (ℓ + 1) = ∅ ↔ nonterminalIntVertices f p ℓ = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, intTreeVertices_succ, mem_nonterminalIntVertices_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun hemp a ⟨ha, hnt⟩ ↦ hemp a ⟨a, ha, hnt, 0, hp, by simp⟩,
    fun hemp b ⟨a, ha, hnt, _⟩ ↦ hemp a ⟨ha, hnt⟩⟩

/-- Once `Padic.intTreeVertices` becomes empty at level $\ell_1$, it remains empty at every level
$\ell_2 \ge \ell_1$. -/
theorem intTreeVertices_eq_empty_of_le {f : ℤ → ℤ} {p ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (hemp : intTreeVertices f p ℓ₁ = ∅) : intTreeVertices f p ℓ₂ = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  clear hℓ
  induction k with
  | zero => simpa using hemp
  | succ k ih =>
    rw [← add_assoc, intTreeVertices_succ, ih]
    simp

/-- The total vertex set $\{(\ell, a) \in \mathbb{N} \times \mathbb{Z} : a \in T_{f, p}(\ell)\}$ of
the integer $p$-adic valuation tree of $f$. -/
def totalIntTreeVertices (f : ℤ → ℤ) (p : ℕ) : Set (ℕ × ℤ) :=
  {q : ℕ × ℤ | q.2 ∈ intTreeVertices f p q.1}

/-- Unfolding identity for `Padic.totalIntTreeVertices`. -/
theorem totalIntTreeVertices_def (f : ℤ → ℤ) (p : ℕ) :
    totalIntTreeVertices f p = {q : ℕ × ℤ | q.2 ∈ intTreeVertices f p q.1} := by rfl

/-- Membership characterization for `Padic.totalIntTreeVertices`. -/
@[simp, grind =] theorem mem_totalIntTreeVertices_iff {f : ℤ → ℤ} {p : ℕ} {q : ℕ × ℤ} :
    q ∈ totalIntTreeVertices f p ↔ q.2 ∈ intTreeVertices f p q.1 := by rfl

/-- The total vertex set `Padic.totalIntTreeVertices` is finite if and only if some level $L$ is
empty. -/
theorem finite_totalIntTreeVertices_iff_exists_eq_empty {f : ℤ → ℤ} {p : ℕ} :
    (totalIntTreeVertices f p).Finite ↔ ∃ L : ℕ, intTreeVertices f p L = ∅ := by
  refine ⟨fun hfin ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · rcases (hfin.image Prod.fst).bddAbove with ⟨B, hB⟩
    refine ⟨B + 1, Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_⟩
    have hle : B + 1 ≤ B := hB ⟨(B + 1, a), mem_totalIntTreeVertices_iff.mpr ha, rfl⟩
    omega
  · refine ((Finset.range L).finite_toSet.biUnion fun ℓ _ ↦
      (finite_intTreeVertices f p ℓ).image (Prod.mk ℓ)).subset ?_
    rintro ⟨ℓ, a⟩ ha
    rw [mem_totalIntTreeVertices_iff] at ha
    have hlt : ℓ < L := lt_of_not_ge fun hge ↦ by
      rw [intTreeVertices_eq_empty_of_le hge hL] at ha; exact ha
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)) ⟨a, ha, rfl⟩

/-- The total vertex set `Padic.totalIntTreeVertices` is infinite if and only if every level $\ell$
is nonempty. -/
theorem infinite_totalIntTreeVertices_iff_forall_nonempty {f : ℤ → ℤ} {p : ℕ} :
    (totalIntTreeVertices f p).Infinite ↔ ∀ ℓ : ℕ, (intTreeVertices f p ℓ).Nonempty := by
  rw [Set.Infinite, finite_totalIntTreeVertices_iff_exists_eq_empty, not_exists]
  exact forall_congr' fun ℓ ↦ Set.ne_empty_iff_nonempty

/-- For $p \ge 1$, the total vertex set `Padic.totalIntTreeVertices` is finite if and only if some
level $L$ has no nonterminal vertices. -/
theorem finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty {f : ℤ → ℤ} {p : ℕ}
    (hp : 1 ≤ p) :
    (totalIntTreeVertices f p).Finite ↔ ∃ L : ℕ, nonterminalIntVertices f p L = ∅ := by
  rw [finite_totalIntTreeVertices_iff_exists_eq_empty]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L, Set.eq_empty_of_subset (fun _ ha ↦ ha.1) hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨L + 1, (intTreeVertices_succ_eq_empty_iff hp).mpr hL⟩⟩

/-- For $p \ge 1$, the total vertex set `Padic.totalIntTreeVertices` is infinite if and only if
every level $\ell$ contains at least one nonterminal vertex. -/
theorem infinite_totalIntTreeVertices_iff_forall_nonterminal_nonempty {f : ℤ → ℤ} {p : ℕ}
    (hp : 1 ≤ p) :
    (totalIntTreeVertices f p).Infinite ↔ ∀ ℓ : ℕ, (nonterminalIntVertices f p ℓ).Nonempty := by
  rw [Set.Infinite, finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty hp, not_exists]
  exact forall_congr' fun ℓ ↦ Set.ne_empty_iff_nonempty

end Padic

namespace Polynomial

/-! ### The Medina--Moll--Rowland $p$-adic root criterion -/

private lemma pow_dvd_eval_appr_of_aeval_eq_zero {p : ℕ} [Fact p.Prime] {Q : ℤ[X]} {α : ℤ_[p]}
    (hα : Polynomial.aeval α Q = 0) (N : ℕ) : (p : ℤ) ^ N ∣ Q.eval (α.appr N : ℤ) := by
  have hspec : (p : ℤ_[p]) ^ N ∣ α - (α.appr N : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec N α)
  have hsub : α - (α.appr N : ℤ_[p]) ∣
      (Q.map (algebraMap ℤ ℤ_[p])).eval α -
        (Q.map (algebraMap ℤ ℤ_[p])).eval (α.appr N : ℤ_[p]) :=
    (Q.map (algebraMap ℤ ℤ_[p])).sub_dvd_eval_sub α (α.appr N : ℤ_[p])
  have heval_α : (Q.map (algebraMap ℤ ℤ_[p])).eval α = 0 := by
    rwa [Polynomial.eval_map_algebraMap]
  have heval_x : (Q.map (algebraMap ℤ ℤ_[p])).eval (α.appr N : ℤ_[p]) =
      ((Q.eval (α.appr N : ℤ) : ℤ) : ℤ_[p]) := by
    rw [Polynomial.eval_map_algebraMap]
    change Polynomial.aeval (algebraMap ℤ ℤ_[p] (α.appr N : ℤ)) Q =
      algebraMap ℤ ℤ_[p] (Q.eval (α.appr N : ℤ))
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (α.appr N : ℤ) Q
  rw [heval_α, heval_x, zero_sub, dvd_neg] at hsub
  have hdvd_padic : (p : ℤ_[p]) ^ N ∣ ((Q.eval (α.appr N : ℤ) : ℤ) : ℤ_[p]) :=
    dvd_trans hspec hsub
  rwa [PadicInt.pow_p_dvd_int_iff] at hdvd_padic

/-- Compactness criterion for $p$-adic integer roots: for a prime $p$, an integer polynomial
$Q \in \mathbb{Z}[X]$ has a root in $\mathbb{Z}_p$ if and only if $Q(x) \equiv 0 \pmod{p^N}$ is
solvable in $\mathbb{Z}$ for every $N \in \mathbb{N}$. -/
theorem exists_aeval_padicInt_eq_zero_iff_forall_exists_pow_dvd {p : ℕ} [Fact p.Prime]
    (Q : ℤ[X]) :
    (∃ α : ℤ_[p], Polynomial.aeval α Q = 0) ↔ ∀ N : ℕ, ∃ x : ℤ, (p : ℤ) ^ N ∣ Q.eval x := by
  refine ⟨fun ⟨α, hα⟩ N ↦ ⟨(α.appr N : ℤ), pow_dvd_eval_appr_of_aeval_eq_zero hα N⟩, ?_⟩
  contrapose!
  intro hno
  have hcont_aeval : Continuous (fun α : ℤ_[p] ↦ Polynomial.aeval α Q) := by
    have heq : (fun α : ℤ_[p] ↦ Polynomial.aeval α Q) =
        fun α : ℤ_[p] ↦ (Q.map (algebraMap ℤ ℤ_[p])).eval α := by
      funext α; rw [Polynomial.eval_map_algebraMap]
    rw [heq]; exact (Q.map (algebraMap ℤ ℤ_[p])).continuous
  have hcont : Continuous (fun α : ℤ_[p] ↦ ‖Polynomial.aeval α Q‖) :=
    continuous_norm.comp hcont_aeval
  rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn with ⟨α₀, _, hmin⟩
  have hpos : 0 < ‖Polynomial.aeval α₀ Q‖ := norm_pos_iff.mpr (hno α₀)
  rcases PadicInt.exists_pow_neg_lt p hpos with ⟨N, hN⟩
  refine ⟨N, fun x hdvd ↦ ?_⟩
  rw [← PadicInt.norm_int_le_pow_iff_dvd] at hdvd
  have heval : ((Q.eval x : ℤ) : ℤ_[p]) = Polynomial.aeval (x : ℤ_[p]) Q := by
    symm
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x Q
  rw [heval] at hdvd
  have hle : ‖Polynomial.aeval α₀ Q‖ ≤ ‖Polynomial.aeval (x : ℤ_[p]) Q‖ :=
    hmin (Set.mem_univ (x : ℤ_[p]))
  linarith

/-- Medina--Moll--Rowland $p$-adic root criterion: for a prime $p$ and any integer polynomial
$Q \in \mathbb{Z}[X]$, the total vertex set of the $p$-adic valuation tree of $x \mapsto Q(x)$ is
infinite if and only if $Q$ vanishes at some $p$-adic integer $\alpha \in \mathbb{Z}_p$. -/
theorem infinite_totalIntTreeVertices_iff_exists_aeval_eq_zero {p : ℕ} [hp : Fact p.Prime]
    (Q : ℤ[X]) :
    (Padic.totalIntTreeVertices (fun x ↦ Q.eval x) p).Infinite ↔
      ∃ α : ℤ_[p], Polynomial.aeval α Q = 0 := by
  let f : ℤ → ℤ := fun x ↦ Q.eval x
  refine ⟨?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · contrapose!
    intro hno
    have hno' : ¬ ∃ α : ℤ_[p], Polynomial.aeval α Q = 0 := not_exists.mpr hno
    rw [exists_aeval_padicInt_eq_zero_iff_forall_exists_pow_dvd] at hno'
    push Not at hno'
    rcases hno' with ⟨L, hL⟩
    rw [Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty hp.out.pos]
    refine ⟨L, Set.eq_empty_iff_forall_notMem.mpr fun a ⟨_, hnt⟩ ↦ hnt ?_⟩
    have hfa_ne : Q.eval a ≠ 0 := fun h0 ↦ hL a (h0 ▸ dvd_zero _)
    have hval_lt : padicValInt p (Q.eval a) < L := lt_of_not_ge fun hge ↦
      hL a ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one L (Q.eval a)).mpr (Or.inr hge))
    exact Padic.isIntTerminalClass_of_padicValInt_lt hp.out hfa_ne hval_lt
      fun x hx ↦ Q.eval_modEq_of_modEq hx
  · rw [Padic.infinite_totalIntTreeVertices_iff_forall_nonterminal_nonempty hp.out.pos]
    have hnt : ∀ ℓ : ℕ, ¬ Padic.IsIntTerminalClass f p ℓ (α.appr ℓ : ℤ) := by
      intro ℓ ht
      rcases Padic.isIntTerminalClass_iff.mp ht with ⟨v, hv⟩
      let m := max ℓ (v + 1)
      have hℓm : ℓ ≤ m := le_max_left ℓ (v + 1)
      have hmono : α.appr ℓ ≤ α.appr m := α.appr_mono hℓm
      have hdvd_nat : p ^ ℓ ∣ α.appr m - α.appr ℓ := α.dvd_appr_sub_appr ℓ m hℓm
      have hmod : (α.appr m : ℤ) ≡ (α.appr ℓ : ℤ) [ZMOD (p : ℤ) ^ ℓ] := by
        rw [Int.modEq_iff_dvd]
        rcases hdvd_nat with ⟨c, hc⟩
        refine ⟨-(c : ℤ), ?_⟩
        have hadd : α.appr m = α.appr ℓ + p ^ ℓ * c := by omega
        push_cast [hadd]; ring
      rcases hv (α.appr m : ℤ) hmod with ⟨hfx_ne, hfx_val⟩
      have hdvd_m : (p : ℤ) ^ m ∣ Q.eval (α.appr m : ℤ) := pow_dvd_eval_appr_of_aeval_eq_zero hα m
      have hdvd_v1 : (p : ℤ) ^ (v + 1) ∣ Q.eval (α.appr m : ℤ) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (le_max_right ℓ (v + 1))) hdvd_m
      have hle : v + 1 ≤ padicValInt p (Q.eval (α.appr m : ℤ)) :=
        ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one (v + 1)
          (Q.eval (α.appr m : ℤ))).mp hdvd_v1).resolve_left hfx_ne
      rw [hfx_val] at hle; omega
    have hmem : ∀ ℓ : ℕ, (α.appr ℓ : ℤ) ∈ Padic.intTreeVertices f p ℓ := by
      intro ℓ
      induction ℓ with
      | zero => simp [PadicInt.appr]
      | succ ℓ ih =>
        rw [Padic.intTreeVertices_succ]
        have hmono : α.appr ℓ ≤ α.appr (ℓ + 1) := α.appr_mono (Nat.le_succ ℓ)
        rcases α.dvd_appr_sub_appr ℓ (ℓ + 1) (Nat.le_succ ℓ) with ⟨j, hj⟩
        have hadd : α.appr (ℓ + 1) = α.appr ℓ + j * p ^ ℓ := by
          have : α.appr (ℓ + 1) = α.appr ℓ + p ^ ℓ * j := by omega
          simpa [mul_comm] using this
        have hj_lt : j < p := by
          have hlt : α.appr (ℓ + 1) < p ^ (ℓ + 1) := α.appr_lt (ℓ + 1)
          rw [hadd] at hlt
          exact lt_of_not_ge fun hge ↦ Nat.not_lt_of_ge (calc
            p ^ (ℓ + 1) = p * p ^ ℓ := by ring
            _ ≤ j * p ^ ℓ := Nat.mul_le_mul_right _ hge
            _ ≤ α.appr ℓ + j * p ^ ℓ := Nat.le_add_left _ _) hlt
        refine ⟨(α.appr ℓ : ℤ), ih, hnt ℓ, j, hj_lt, ?_⟩
        exact_mod_cast hadd
    exact fun ℓ ↦ ⟨(α.appr ℓ : ℤ), Padic.mem_nonterminalIntVertices_iff.mpr ⟨hmem ℓ, hnt ℓ⟩⟩

/-- Dual form of the Medina--Moll--Rowland criterion: for a prime $p$ and any $Q \in \mathbb{Z}[X]$,
the total vertex set of the $p$-adic valuation tree of $x \mapsto Q(x)$ is finite if and only if $Q$
has no root in $\mathbb{Z}_p$. -/
theorem finite_totalIntTreeVertices_iff_forall_aeval_ne_zero {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) :
    (Padic.totalIntTreeVertices (fun x ↦ Q.eval x) p).Finite ↔
      ∀ α : ℤ_[p], Polynomial.aeval α Q ≠ 0 := by
  rw [← Set.not_infinite, infinite_totalIntTreeVertices_iff_exists_aeval_eq_zero, not_exists]

/-- Congruence-solvability form of the Medina--Moll--Rowland criterion: for a prime $p$ and any
$Q \in \mathbb{Z}[X]$, the total vertex set of the $p$-adic valuation tree of $x \mapsto Q(x)$ is
infinite if and only if $Q(x) \equiv 0 \pmod{p^N}$ is solvable in $\mathbb{Z}$ for every
$N \in \mathbb{N}$. -/
theorem infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd {p : ℕ} [Fact p.Prime]
    (Q : ℤ[X]) :
    (Padic.totalIntTreeVertices (fun x ↦ Q.eval x) p).Infinite ↔
      ∀ N : ℕ, ∃ x : ℤ, (p : ℤ) ^ N ∣ Q.eval x :=
  (infinite_totalIntTreeVertices_iff_exists_aeval_eq_zero Q).trans
    (exists_aeval_padicInt_eq_zero_iff_forall_exists_pow_dvd Q)

/-! ### Concrete $2$-adic examples -/

/-- At $p = 2$, the $2$-adic valuation tree of $x^2 + 7$ is infinite. -/
theorem infinite_totalIntTreeVertices_X_sq_add_seven :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 7) 2).Infinite := by
  have heq : (fun x : ℤ ↦ x ^ 2 + 7) = fun x : ℤ ↦ (X ^ 2 + 7 : ℤ[X]).eval x := by
    ext x; simp
  rw [heq, infinite_totalIntTreeVertices_iff_exists_aeval_eq_zero]
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[2]) (X ^ 2 + 7 : ℤ[X])‖ <
      ‖Polynomial.aeval (1 : ℤ_[2]) (X ^ 2 + 7 : ℤ[X]).derivative‖ ^ 2 := by
    have heval : Polynomial.aeval (1 : ℤ_[2]) (X ^ 2 + 7 : ℤ[X]) = (2 : ℤ_[2]) ^ 3 := by
      rw [show (7 : ℤ[X]) = C 7 by simp, map_add, map_pow, aeval_X, aeval_C]
      norm_num
    have hderiv : Polynomial.aeval (1 : ℤ_[2]) (X ^ 2 + 7 : ℤ[X]).derivative = (2 : ℤ_[2]) := by
      have hd : (X ^ 2 + 7 : ℤ[X]).derivative = C 2 * X := by
        rw [show (7 : ℤ[X]) = C 7 by simp, derivative_add, derivative_X_pow, derivative_C]
        simp
      rw [hd, map_mul, aeval_C, aeval_X, mul_one]
      rfl
    have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    rw [heval, hderiv, norm_pow, h2]
    norm_num
  rcases hensels_lemma hnorm with ⟨α, hα, -⟩
  exact ⟨α, hα⟩

/-- At $p = 2$, the $2$-adic valuation tree of $x^2 + 1$ is finite. -/
theorem finite_totalIntTreeVertices_X_sq_add_one :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 1) 2).Finite := by
  have heq : (fun x : ℤ ↦ x ^ 2 + 1) = fun x : ℤ ↦ (X ^ 2 + 1 : ℤ[X]).eval x := by
    ext x; simp
  rw [heq, ← Set.not_infinite, infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd]
  push Not
  refine ⟨2, fun x ⟨c, hc⟩ ↦ ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_one] at hc
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    rw [h] at hc; norm_num at hc; omega
  · have h : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
    rw [h] at hc; norm_num at hc; omega

/-- At $p = 2$, the $2$-adic valuation tree of $x^3 + 1$ is infinite. -/
theorem infinite_totalIntTreeVertices_X_cube_add_one :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 3 + 1) 2).Infinite := by
  have heq : (fun x : ℤ ↦ x ^ 3 + 1) = fun x : ℤ ↦ (X ^ 3 + 1 : ℤ[X]).eval x := by
    ext x; simp
  rw [heq, infinite_totalIntTreeVertices_iff_exists_aeval_eq_zero]
  exact ⟨-1, by simp; ring⟩

/-- At $p = 2$, the $2$-adic valuation tree of $x^3 + 2$ is finite. -/
theorem finite_totalIntTreeVertices_X_cube_add_two :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 3 + 2) 2).Finite := by
  have heq : (fun x : ℤ ↦ x ^ 3 + 2) = fun x : ℤ ↦ (X ^ 3 + 2 : ℤ[X]).eval x := by
    ext x; simp
  rw [heq, ← Set.not_infinite, infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd]
  push Not
  refine ⟨2, fun x ⟨c, hc⟩ ↦ ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_ofNat] at hc
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) ^ 3 + 2 = 4 * (2 * k ^ 3) + 2 := by ring
    rw [h] at hc; norm_num at hc; omega
  · have h : (2 * k + 1) ^ 3 + 2 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k + 1) + 1 := by ring
    rw [h] at hc; norm_num at hc; omega

end Polynomial
