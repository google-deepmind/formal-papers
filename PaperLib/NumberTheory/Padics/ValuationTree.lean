module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.FieldTheory.Finite.Basic

/-!
# $p$-adic Valuation Trees of Periodic Sequences and First-Order Polynomial Lifting

This module develops two general $p$-adic tools: first-order polynomial Taylor congruences modulo
prime and composite powers over $\mathbb{Z}$, and $p$-adic valuation trees of periodic
positive-integer sequences together with a general first-order linear-lifting criterion for unique
infinite nonterminal branches.

## Main declarations

- `Polynomial.eval_modEq_of_modEq`, `Polynomial.eval_add_mul_pow_modEq`,
  `Polynomial.eval_add_mul_natPow_modEq`: congruence invariance and first-order Taylor expansion of
  integer polynomials modulo $m^{r+1}$.
- `Padic.congruenceClass`, `Padic.IsTerminalClass`, `Padic.treeVertices`,
  `Padic.nonterminalVertices`, `Padic.IsSimpleBranch`: level-$k$ congruence classes, terminal
  vertices, recursive valuation tree vertices, nonterminal vertices, and simple branches.
- `Padic.existsUnique_linearLiftSeq`, `Padic.linearLiftSeq`, `Padic.isSimpleBranch_of_linearLift`,
  `Padic.padicValNat_eq_one_of_linearLift_zero_slope`: existence, uniqueness, valuation dichotomy,
  simple-branch transfer, and zero-slope termination for first-order linear lifting.
- `Padic.isSimpleBranch_id_three`, `Padic.isSimpleBranch_add_one_three`,
  `Padic.isTerminalClass_const_three`, `Padic.not_isSimpleBranch_const_three`: worked examples of
  simple branches and terminal classes at $p = 3$.

## References

* Rigoberto Flórez, Robinson Higuita-Diaz, José L. Ramírez, *On $p$-Adic Valuation Trees Arising
  from Laplace Transform of Fibonacci Polynomials*, arXiv:2610.37356 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Polynomial

/-- Integer polynomial evaluation preserves congruence modulo any modulus $m \in \mathbb{Z}$. -/
theorem eval_modEq_of_modEq (f : ℤ[X]) {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    f.eval a ≡ f.eval b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢; exact dvd_trans h (f.sub_dvd_eval_sub b a)

/-- First-order Taylor congruence for integer polynomials modulo $m^{r+1}$ for $r \ge 1$. -/
theorem eval_add_mul_pow_modEq (f : ℤ[X]) (a j m : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    f.eval (a + j * m ^ r) ≡ f.eval a + j * m ^ r * f.derivative.eval a [ZMOD m ^ (r + 1)] := by
  rcases f.exists_mul_sq_add_linear_part_eq_eval_add a (j * m ^ r) with ⟨c, hc⟩
  have hsub : f.eval a + j * m ^ r * f.derivative.eval a - f.eval (a + j * m ^ r) =
      -(c * j ^ 2) * m ^ (2 * r) := by rw [← hc]; ring
  exact Int.modEq_iff_dvd.mpr (hsub ▸ dvd_mul_of_dvd_right (pow_dvd_pow m (by omega)) _)

/-- First-order Taylor congruence for integer polynomials modulo $p^{r+1}$ for $p \in \mathbb{N}$
and $r \ge 1$. -/
theorem eval_add_mul_natPow_modEq (f : ℤ[X]) (a j : ℤ) (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    f.eval (a + j * (p : ℤ) ^ r) ≡
      f.eval a + j * (p : ℤ) ^ r * f.derivative.eval a [ZMOD (p : ℤ) ^ (r + 1)] :=
  f.eval_add_mul_pow_modEq a j (p : ℤ) hr

end Polynomial

namespace Padic

private lemma add_mul_modEq_self (a m c : ℕ) : a + m * c ≡ a [MOD m] := by
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma add_mul_right_modEq_self (a c m : ℕ) : a + c * m ≡ a [MOD m] := by
  rw [mul_comm]; exact add_mul_modEq_self a m c

private lemma padicValNat_eq_of_dvd_of_not_dvd {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0)
    (hdvd : p ^ k ∣ n) (hndvd : ¬ (p ^ (k + 1) ∣ n)) : padicValNat p n = k := by
  have hle : k ≤ padicValNat p n := by
    rwa [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp hn]
  have hlt : padicValNat p n < k + 1 := lt_of_not_ge fun hge ↦
    hndvd ((Nat.pow_dvd_iff_le_multiplicity hp hn).mpr (Nat.padicValNat_def ▸ hge))
  omega

private lemma eq_add_div_mul_and_lt {u n p k : ℕ} (hmod : n ≡ u [MOD p ^ (k + 1)])
    (hu_lt : u < p ^ (k + 1)) (hn_lt : n < p ^ (k + 2)) :
    n = u + (n / p ^ (k + 1)) * p ^ (k + 1) ∧ n / p ^ (k + 1) < p := by
  have hrem : n % p ^ (k + 1) = u := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hu_lt] at hmod
  have heq : n = u + (n / p ^ (k + 1)) * p ^ (k + 1) := by
    have := Nat.mod_add_div n (p ^ (k + 1)); rw [hrem, mul_comm] at this; exact this.symm
  refine ⟨heq, lt_of_not_ge fun hge ↦ Nat.not_lt_of_ge ?_ hn_lt⟩
  calc
    p ^ (k + 2) = p * p ^ (k + 1) := by ring
    _ ≤ (n / p ^ (k + 1)) * p ^ (k + 1) := Nat.mul_le_mul_right _ hge
    _ ≤ u + (n / p ^ (k + 1)) * p ^ (k + 1) := Nat.le_add_left _ _
    _ = n := heq.symm

private lemma add_mul_pow_lt {u j p k : ℕ} (hu : u < p ^ (k + 1)) (hj : j < p) :
    u + j * p ^ (k + 1) < p ^ (k + 2) := calc
  u + j * p ^ (k + 1) < p ^ (k + 1) + j * p ^ (k + 1) := Nat.add_lt_add_right hu _
  _ = (j + 1) * p ^ (k + 1) := by ring
  _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ hj
  _ = p ^ (k + 2) := by ring

/-! ### Level-$k$ congruence classes and $p$-adic valuation trees -/

/-- The level-$k$ congruence class $\{n \in \mathbb{N} : n \ge 1,\; n \equiv r \pmod{d p^{k+1}}\}$
associated with base period $d$, modulus base $p$, depth $k$, and residue $r$. -/
def congruenceClass (d p k r : ℕ) : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD d * p ^ (k + 1)]}

theorem congruenceClass_def (d p k r : ℕ) :
    congruenceClass d p k r = {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD d * p ^ (k + 1)]} := by rfl

@[simp, grind =] theorem mem_congruenceClass_iff {d p k r n : ℕ} :
    n ∈ congruenceClass d p k r ↔ 1 ≤ n ∧ n ≡ r [MOD d * p ^ (k + 1)] := by rfl

/-- Level-$k$ congruence classes depend only on the residue modulo $d p^{k+1}$. -/
theorem congruenceClass_congr {d p k r₁ r₂ : ℕ} (h : r₁ ≡ r₂ [MOD d * p ^ (k + 1)]) :
    congruenceClass d p k r₁ = congruenceClass d p k r₂ := by
  ext n; exact and_congr_right fun _ ↦ ⟨fun hn ↦ hn.trans h, fun hn ↦ hn.trans h.symm⟩

/-- Every level-$k$ congruence class with $d \ge 1$ and $p \ge 1$ is nonempty. -/
theorem congruenceClass_nonempty {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) (k r : ℕ) :
    (congruenceClass d p k r).Nonempty := by
  have hpos : 0 < d * p ^ (k + 1) := Nat.mul_pos hd (Nat.pow_pos hp)
  refine ⟨r + d * p ^ (k + 1), mem_congruenceClass_iff.mpr ⟨by omega, ?_⟩⟩
  simpa only [mul_one] using add_mul_modEq_self r (d * p ^ (k + 1)) 1

/-- Each level-$k$ congruence class partitions into $p$ child classes at level $k + 1$. -/
theorem congruenceClass_eq_biUnion_children {p : ℕ} (d : ℕ) (hp : 1 ≤ p) (k a : ℕ) :
    congruenceClass d p k a =
      ⋃ j ∈ Finset.range p, congruenceClass d p (k + 1) (a + d * p ^ (k + 1) * j) := by
  ext n; simp only [Set.mem_iUnion, Finset.mem_range, mem_congruenceClass_iff]
  refine ⟨fun ⟨hn1, hmod⟩ ↦ ?_, fun ⟨j, _, hn1, hmod⟩ ↦
    ⟨hn1, (hmod.of_dvd ⟨p, by ring⟩).trans (add_mul_modEq_self a (d * p ^ (k + 1)) j)⟩⟩
  let M := d * p ^ (k + 1); let qa := a / M
  set r_qa := qa % p; set q_qa := qa / p
  let t := n / M + (p - r_qa)
  refine ⟨t % p, Nat.mod_lt t hp, hn1, ?_⟩
  have hdiv : a % M + M * (n / M) = n := (show n % M = a % M from hmod) ▸ Nat.mod_add_div n M
  have hdiv_qa : r_qa + p * q_qa = qa := Nat.mod_add_div qa p
  have hlt_qa : r_qa < p := Nat.mod_lt qa hp
  have h1 : qa + t = n / M + p * (q_qa + 1) := by
    dsimp only [t]; rw [Nat.mul_add, Nat.mul_one, ← hdiv_qa]; omega
  have hj_mod : qa + t % p ≡ n / M [MOD p] :=
    (Nat.ModEq.add_left _ (Nat.mod_modEq t p)).trans (h1 ▸ add_mul_modEq_self _ p (q_qa + 1))
  have hpow : d * p ^ (k + 2) = M * p := by dsimp only [M]; ring
  rw [hpow, ← hdiv]
  exact ((Nat.ModEq.add_left _ (Nat.ModEq.mul_left' M hj_mod)).symm).trans
    (by rw [mul_add, ← add_assoc, Nat.mod_add_div a M])

/-- Distinct child indices $j_1 \ne j_2$ in $\{0, \dots, p - 1\}$ define disjoint level-$(k + 1)$
congruence classes. -/
theorem disjoint_congruenceClass_children {d p k a j₁ j₂ : ℕ} (hd : 1 ≤ d)
    (hj₁ : j₁ < p) (hj₂ : j₂ < p) (hne : j₁ ≠ j₂) :
    Disjoint (congruenceClass d p (k + 1) (a + d * p ^ (k + 1) * j₁))
      (congruenceClass d p (k + 1) (a + d * p ^ (k + 1) * j₂)) := by
  rw [Set.disjoint_left]; intro n hn₁ hn₂
  have hpow : d * p ^ (k + 2) = d * p ^ (k + 1) * p := by ring
  have hmod := hpow ▸
    (mem_congruenceClass_iff.mp hn₁).2.symm.trans (mem_congruenceClass_iff.mp hn₂).2
  have hcancel := Nat.ModEq.add_left_cancel' a hmod
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcancel
  have hj := Nat.mul_left_cancel (Nat.mul_pos hd (Nat.pow_pos (by omega))) hcancel
  rw [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hj; exact hne hj

/-- A level-$k$ congruence class is terminal for $s : \mathbb{N} \to \mathbb{N}$ at $p$ if
$v_p(s(n))$ is constant across all $n \ge 1$ in the congruence class. -/
def IsTerminalClass (s : ℕ → ℕ) (d p k a : ℕ) : Prop :=
  ∃ v : ℕ, ∀ n ∈ congruenceClass d p k a, padicValNat p (s n) = v

theorem isTerminalClass_def (s : ℕ → ℕ) (d p k a : ℕ) :
    IsTerminalClass s d p k a =
      (∃ v : ℕ, ∀ n ∈ congruenceClass d p k a, padicValNat p (s n) = v) := by rfl

theorem isTerminalClass_iff {s : ℕ → ℕ} {d p k a : ℕ} :
    IsTerminalClass s d p k a ↔
      ∃ v : ℕ, ∀ n ∈ congruenceClass d p k a, padicValNat p (s n) = v := by rfl

/-- Terminality of a level-$k$ congruence class depends only on the residue modulo $d p^{k+1}$. -/
theorem isTerminalClass_of_modEq {s : ℕ → ℕ} {d p k a b : ℕ}
    (h : a ≡ b [MOD d * p ^ (k + 1)]) (ht : IsTerminalClass s d p k a) :
    IsTerminalClass s d p k b := by rwa [isTerminalClass_iff, ← congruenceClass_congr h]

theorem isTerminalClass_congr {s : ℕ → ℕ} {d p k a b : ℕ} (h : a ≡ b [MOD d * p ^ (k + 1)]) :
    IsTerminalClass s d p k a ↔ IsTerminalClass s d p k b :=
  ⟨isTerminalClass_of_modEq h, isTerminalClass_of_modEq h.symm⟩

theorem not_isTerminalClass_iff {s : ℕ → ℕ} {d p k a : ℕ} :
    ¬ IsTerminalClass s d p k a ↔
      ∀ v : ℕ, ∃ n ∈ congruenceClass d p k a, padicValNat p (s n) ≠ v := by
  rw [isTerminalClass_iff]; push Not; rfl

/-- Canonical residue representatives of the $p$-adic valuation tree of $s$ at depth $k$, rooted at
$r \bmod d p$. Nonterminal vertices at depth $k$ split into $p$ children at depth $k + 1$. -/
def treeVertices (s : ℕ → ℕ) (d p r : ℕ) : ℕ → Set ℕ
  | 0 => {r % (d * p)}
  | k + 1 => {b : ℕ | ∃ a ∈ treeVertices s d p r k, ¬ IsTerminalClass s d p k a ∧
      ∃ j < p, b = a + d * p ^ (k + 1) * j}

@[simp, grind =] theorem treeVertices_zero (s : ℕ → ℕ) (d p r : ℕ) :
    treeVertices s d p r 0 = {r % (d * p)} := by rfl

@[simp, grind =] theorem treeVertices_succ (s : ℕ → ℕ) (d p r k : ℕ) :
    treeVertices s d p r (k + 1) =
      {b : ℕ | ∃ a ∈ treeVertices s d p r k, ¬ IsTerminalClass s d p k a ∧
        ∃ j < p, b = a + d * p ^ (k + 1) * j} := by rfl

/-- Every vertex at depth $k$ in the valuation tree is strictly bounded by $d p^{k+1}$. -/
theorem lt_of_mem_treeVertices {s : ℕ → ℕ} {d p r k a : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (ha : a ∈ treeVertices s d p r k) : a < d * p ^ (k + 1) := by
  induction k generalizing a with
  | zero =>
    simp only [treeVertices_zero, Set.mem_singleton_iff] at ha
    rw [ha, zero_add, pow_one]; exact Nat.mod_lt r (Nat.mul_pos hd hp)
  | succ k ih =>
    rcases ha with ⟨a₀, ha₀, _, j, hj, rfl⟩
    calc
      a₀ + d * p ^ (k + 1) * j < d * p ^ (k + 1) + d * p ^ (k + 1) * j :=
        Nat.add_lt_add_right (ih ha₀) _
      _ = d * p ^ (k + 1) * (j + 1) := by ring
      _ ≤ d * p ^ (k + 1) * p := Nat.mul_le_mul_left _ hj
      _ = d * p ^ (k + 2) := by ring

/-- Every vertex in the valuation tree rooted at $r$ is congruent to $r$ modulo $d p$. -/
theorem modEq_of_mem_treeVertices {s : ℕ → ℕ} {d p r k a : ℕ}
    (ha : a ∈ treeVertices s d p r k) : a ≡ r [MOD d * p] := by
  induction k generalizing a with
  | zero =>
    simp only [treeVertices_zero, Set.mem_singleton_iff] at ha
    exact ha ▸ Nat.mod_modEq r (d * p)
  | succ k ih =>
    rcases ha with ⟨a₀, ha₀, _, j, _, rfl⟩
    have hmul : a₀ + d * p ^ (k + 1) * j = a₀ + d * p * (p ^ k * j) := by ring
    exact hmul ▸ (add_mul_modEq_self a₀ (d * p) (p ^ k * j)).trans (ih ha₀)

/-- The set of nonterminal vertices at depth $k$ in the $p$-adic valuation tree of $s$. -/
def nonterminalVertices (s : ℕ → ℕ) (d p r k : ℕ) : Set ℕ :=
  {a ∈ treeVertices s d p r k | ¬ IsTerminalClass s d p k a}

theorem nonterminalVertices_def (s : ℕ → ℕ) (d p r k : ℕ) :
    nonterminalVertices s d p r k = {a ∈ treeVertices s d p r k | ¬ IsTerminalClass s d p k a} := by
  rfl

@[simp, grind =] theorem mem_nonterminalVertices_iff {s : ℕ → ℕ} {d p r k a : ℕ} :
    a ∈ nonterminalVertices s d p r k ↔
      a ∈ treeVertices s d p r k ∧ ¬ IsTerminalClass s d p k a := by rfl

/-- `nonterminalVertices` depends on the root residue $r$ only modulo $d p$. -/
theorem nonterminalVertices_congr {s : ℕ → ℕ} {d p r₁ r₂ k : ℕ} (h : r₁ ≡ r₂ [MOD d * p]) :
    nonterminalVertices s d p r₁ k = nonterminalVertices s d p r₂ k := by
  have htree : ∀ m, treeVertices s d p r₁ m = treeVertices s d p r₂ m := fun m ↦ by
    induction m with
    | zero => rw [treeVertices_zero, treeVertices_zero, (show r₁ % (d * p) = r₂ % (d * p) from h)]
    | succ m ih => rw [treeVertices_succ, treeVertices_succ, ih]
  rw [nonterminalVertices_def, nonterminalVertices_def, htree k]

/-- The valuation tree rooted at $r \bmod d p$ is a simple branch if every depth $k \ge 0$ contains
a unique nonterminal vertex. -/
def IsSimpleBranch (s : ℕ → ℕ) (d p r : ℕ) : Prop :=
  ∀ k : ℕ, ∃! a : ℕ, a ∈ nonterminalVertices s d p r k

theorem isSimpleBranch_def (s : ℕ → ℕ) (d p r : ℕ) :
    IsSimpleBranch s d p r = (∀ k : ℕ, ∃! a : ℕ, a ∈ nonterminalVertices s d p r k) := by rfl

theorem isSimpleBranch_iff {s : ℕ → ℕ} {d p r : ℕ} :
    IsSimpleBranch s d p r ↔ ∀ k : ℕ, ∃! a : ℕ, a ∈ nonterminalVertices s d p r k := by rfl

/-- `IsSimpleBranch` depends on the root residue $r$ only modulo $d p$. -/
theorem isSimpleBranch_of_modEq {s : ℕ → ℕ} {d p r₁ r₂ : ℕ}
    (h : r₁ ≡ r₂ [MOD d * p]) (hsb : IsSimpleBranch s d p r₁) : IsSimpleBranch s d p r₂ := by
  rw [isSimpleBranch_iff] at hsb ⊢; exact fun k ↦ nonterminalVertices_congr h ▸ hsb k

theorem isSimpleBranch_congr {s : ℕ → ℕ} {d p r₁ r₂ : ℕ} (h : r₁ ≡ r₂ [MOD d * p]) :
    IsSimpleBranch s d p r₁ ↔ IsSimpleBranch s d p r₂ :=
  ⟨isSimpleBranch_of_modEq h, isSimpleBranch_of_modEq h.symm⟩

/-- If the root congruence class at depth $0$ is already terminal, the valuation tree cannot form a
simple branch. -/
theorem not_isSimpleBranch_of_isTerminalClass_zero {s : ℕ → ℕ} {d p r : ℕ}
    (ht : IsTerminalClass s d p 0 r) : ¬ IsSimpleBranch s d p r := by
  intro hsb; rcases isSimpleBranch_iff.mp hsb 0 with ⟨a, ha_mem_nt, _⟩
  rcases mem_nonterminalVertices_iff.mp ha_mem_nt with ⟨ha_mem, ha_nt⟩
  simp only [treeVertices_zero, Set.mem_singleton_iff] at ha_mem; subst ha_mem
  have hmod : r ≡ r % (d * p ^ (0 + 1)) [MOD d * p ^ (0 + 1)] := by
    rw [zero_add, pow_one]; exact (Nat.mod_modEq r (d * p)).symm
  exact ha_nt (by simpa [zero_add, pow_one] using isTerminalClass_of_modEq hmod ht)

/-- Inductive characterization of the nonterminal vertex set when a sequence $w$ traces the unique
nonterminal child at every depth. -/
theorem nonterminalVertices_eq_singleton_of_unique_seq {s : ℕ → ℕ} {d p r : ℕ} {w : ℕ → ℕ}
    (hw0 : w 0 = r % (d * p)) (hstep : ∀ k, ∃ j < p, w (k + 1) = w k + d * p ^ (k + 1) * j)
    (hnt : ∀ k, ¬ IsTerminalClass s d p k (w k))
    (hterm : ∀ k, ∀ j < p, w k + d * p ^ (k + 1) * j ≠ w (k + 1) →
      IsTerminalClass s d p (k + 1) (w k + d * p ^ (k + 1) * j)) :
    ∀ k, nonterminalVertices s d p r k = {w k} := fun k ↦ by
  induction k with
  | zero =>
    ext a; simp only [mem_nonterminalVertices_iff, treeVertices_zero, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1.trans hw0.symm, fun h ↦ ⟨h.trans hw0, h ▸ hnt 0⟩⟩
  | succ k ih =>
    ext b; simp only [mem_nonterminalVertices_iff, treeVertices_succ, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, ha_tree, ha_nt, j, hj, rfl⟩, hb_nt⟩
      have ha_eq : a = w k := by
        have : a ∈ nonterminalVertices s d p r k := mem_nonterminalVertices_iff.mpr ⟨ha_tree, ha_nt⟩
        rwa [ih, Set.mem_singleton_iff] at this
      subst ha_eq; by_contra hne; exact hb_nt (hterm k j hj hne)
    · rintro rfl; have hwk_mem : w k ∈ nonterminalVertices s d p r k := by simp [ih]
      rw [mem_nonterminalVertices_iff] at hwk_mem; rcases hstep k with ⟨j, hj, hw_succ⟩
      exact ⟨⟨w k, hwk_mem.1, hwk_mem.2, j, hj, hw_succ⟩, hnt (k + 1)⟩

/-- If a sequence $w$ starts at $r \bmod d p$, steps to a valid child at every depth, stays
nonterminal, and makes all sibling children terminal, then the valuation tree is a simple branch. -/
theorem isSimpleBranch_of_unique_nonterminal_seq {s : ℕ → ℕ} {d p r : ℕ} {w : ℕ → ℕ}
    (hw0 : w 0 = r % (d * p)) (hstep : ∀ k, ∃ j < p, w (k + 1) = w k + d * p ^ (k + 1) * j)
    (hnt : ∀ k, ¬ IsTerminalClass s d p k (w k))
    (hterm : ∀ k, ∀ j < p, w k + d * p ^ (k + 1) * j ≠ w (k + 1) →
      IsTerminalClass s d p (k + 1) (w k + d * p ^ (k + 1) * j)) : IsSimpleBranch s d p r := by
  rw [isSimpleBranch_iff]; intro k
  rw [nonterminalVertices_eq_singleton_of_unique_seq hw0 hstep hnt hterm k]
  exact ⟨w k, rfl, fun _ ha ↦ ha⟩

/-! ### First-order linear lifting and simple-branch theorem -/

private abbrev IsLinearLift (p : ℕ) (g : ℕ → ℕ) (m₀ a : ℕ) (δ : ℤ) : Prop :=
  ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
    (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)]

/-- A first-order linear lifting law modulo $p^{r+1}$ implies invariance modulo $p^r$. -/
theorem modEq_of_linearLift {p : ℕ} {g : ℕ → ℕ} {m₀ a : ℕ} {δ : ℤ}
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : m₀ ≤ m) (hma : m ≡ a [MOD p]) (t : ℕ) :
    g (m + t * p ^ r) ≡ g m [MOD p ^ r] := by
  have hdvd : (p : ℤ) ^ r ∣ (p : ℤ) ^ (r + 1) := ⟨p, by ring⟩
  have h2 := (hlift r hr m hm hma t).of_dvd hdvd; rw [Int.modEq_iff_dvd] at h2
  have h3 : (p : ℤ) ^ r ∣ (g (m + t * p ^ r) : ℤ) - (g m : ℤ) := by
    simpa using dvd_sub (⟨(t : ℤ) * δ, by ring⟩ : (p : ℤ) ^ r ∣ (t : ℤ) * δ * (p : ℤ) ^ r) h2
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr h3))

private lemma modEq_of_ge_of_modEq_linearLift {p : ℕ} {g : ℕ → ℕ} {m₀ a : ℕ} {δ : ℤ}
    (hlift : IsLinearLift p g m₀ a δ) {r : ℕ} (hr : 1 ≤ r) {u m : ℕ} (hu : m₀ ≤ u)
    (hua : u ≡ a [MOD p]) (hu_lt : u < p ^ r) (hmu : m ≡ u [MOD p ^ r]) :
    g m ≡ g u [MOD p ^ r] := by
  have hm_mod : m % p ^ r = u := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hu_lt] at hmu
  have hdecomp : m = u + (m / p ^ r) * p ^ r := by
    have := Nat.mod_add_div m (p ^ r); rw [hm_mod, mul_comm] at this; exact this.symm
  exact hdecomp ▸ modEq_of_linearLift hlift hr hu hua (m / p ^ r)

private lemma existsUnique_mod_solve_linear {p : ℕ} (hp : p.Prime) (c δ : ℤ)
    (hδ : ¬ ((p : ℤ) ∣ δ)) : ∃! j : ℕ, j < p ∧ c + (j : ℤ) * δ ≡ 0 [ZMOD (p : ℤ)] := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hδ_ne : (δ : ZMod p) ≠ 0 := fun h0 ↦ hδ ((ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mp h0)
  let x : ZMod p := -(c : ZMod p) * (δ : ZMod p)⁻¹
  refine ⟨x.val, ⟨x.val_lt, ?_⟩, fun j ⟨hj_lt, hj_mod⟩ ↦ ?_⟩
  · rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ_ne, mul_one, add_neg_cancel]
  · rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hj_mod; push_cast at hj_mod
    have hj_eq : (j : ZMod p) = x := by
      rw [← mul_one (j : ZMod p), ← mul_inv_cancel₀ hδ_ne, ← mul_assoc,
        eq_neg_of_add_eq_zero_right hj_mod]
    simpa [ZMod.val_natCast_of_lt hj_lt] using congrArg ZMod.val hj_eq

/-- Single-step Hensel-type linear lift: if $p^r \mid g(u)$ with nonzero modulo-$p$ slope $\delta$,
there is a unique digit $j < p$ lifting divisibility to $p^{r+1} \mid g(u + j p^r)$, characterized
by $(g(u)/p^r) + j \delta \equiv 0 \pmod{p}$. -/
theorem existsUnique_linearLiftStep {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ} {m₀ a : ℕ} {δ : ℤ}
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ)) {r u : ℕ} (hr : 1 ≤ r) (hu : m₀ ≤ u) (hua : u ≡ a [MOD p])
    (hdvd : p ^ r ∣ g u) :
    (∀ j : ℕ, p ^ (r + 1) ∣ g (u + j * p ^ r) ↔
      ((g u / p ^ r : ℕ) : ℤ) + (j : ℤ) * δ ≡ 0 [ZMOD (p : ℤ)]) ∧
    ∃! j : ℕ, j < p ∧ p ^ (r + 1) ∣ g (u + j * p ^ r) := by
  have hgu : (g u : ℤ) = ((g u / p ^ r : ℕ) : ℤ) * (p : ℤ) ^ r := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hiff : ∀ j : ℕ, p ^ (r + 1) ∣ g (u + j * p ^ r) ↔
      ((g u / p ^ r : ℕ) : ℤ) + (j : ℤ) * δ ≡ 0 [ZMOD (p : ℤ)] := fun j ↦ by
    have hmod : (g (u + j * p ^ r) : ℤ) ≡
        (((g u / p ^ r : ℕ) : ℤ) + (j : ℤ) * δ) * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)] := by
      have hadd := (hlift r hr u hu hua j).add_right (g u : ℤ)
      rw [sub_add_cancel, hgu] at hadd; exact hadd.trans (by ring_nf; rfl)
    have hdvd_iff : (p : ℤ) ^ (r + 1) ∣ (g (u + j * p ^ r) : ℤ) ↔
        (p : ℤ) ^ (r + 1) ∣ (((g u / p ^ r : ℕ) : ℤ) + (j : ℤ) * δ) * (p : ℤ) ^ r := by
      rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
      exact ⟨fun h ↦ hmod.symm.trans h, fun h ↦ hmod.trans h⟩
    have hp_pow_ne : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpow_succ : (p : ℤ) ^ (r + 1) = (p : ℤ) * (p : ℤ) ^ r := by ring
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, hdvd_iff, hpow_succ,
      mul_dvd_mul_iff_right hp_pow_ne, ← Int.modEq_zero_iff_dvd]
  rcases existsUnique_mod_solve_linear hp ((g u / p ^ r : ℕ) : ℤ) δ hδ with ⟨j₀, hj₀, huniq⟩
  exact ⟨hiff, j₀, ⟨hj₀.1, (hiff j₀).mpr hj₀.2⟩, fun j hj ↦ huniq j ⟨hj.1, (hiff j).mp hj.2⟩⟩

/-- Existence and uniqueness of the canonical lifting sequence $(u_k)_{k \ge 0}$ for a first-order
linear-lifting sequence $g$ with nonzero modulo-$p$ slope $\delta$. Here $u_k$ represents the
canonical residue modulo $p^{k+1}$ satisfying $p^{k+1} \mid g(u_k)$. -/
theorem existsUnique_linearLiftSeq {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ} {m₀ a : ℕ} {δ : ℤ}
    (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hroot : p ∣ g a)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ)) :
    ∃! u : ℕ → ℕ, u 0 = a ∧ (∀ k, u k < p ^ (k + 1)) ∧
      (∀ k, u (k + 1) ≡ u k [MOD p ^ (k + 1)]) ∧ (∀ k, p ^ (k + 1) ∣ g (u k)) := by
  classical
  let step (k u : ℕ) : ℕ :=
    if h : m₀ ≤ u ∧ u ≡ a [MOD p] ∧ p ^ (k + 1) ∣ g u then
      u + Classical.choose
        ((existsUnique_linearLiftStep hp hlift hδ (Nat.le_add_left 1 k) h.1 h.2.1 h.2.2).2) *
        p ^ (k + 1)
    else u
  let u : ℕ → ℕ := fun k ↦ Nat.rec a step k
  have hu0 : u 0 = a := rfl
  have hinv : ∀ k, m₀ ≤ u k ∧ u k ≡ a [MOD p] ∧ u k < p ^ (k + 1) ∧ p ^ (k + 1) ∣ g (u k) := by
    intro k; induction k with
    | zero => rw [hu0, zero_add, pow_one]; exact ⟨ha_ge, Nat.ModEq.refl a, ha_lt, hroot⟩
    | succ k ih =>
      rcases ih with ⟨hge, hmod, hlt, hdvd⟩
      have hcond : m₀ ≤ u k ∧ u k ≡ a [MOD p] ∧ p ^ (k + 1) ∣ g (u k) := ⟨hge, hmod, hdvd⟩
      let hex := (existsUnique_linearLiftStep hp hlift hδ (Nat.le_add_left 1 k) hge hmod hdvd).2
      have hj_spec := (Classical.choose_spec hex).1
      have hstep_eq : u (k + 1) = u k + Classical.choose hex * p ^ (k + 1) := dite_eq_left hcond
      rw [hstep_eq]; refine ⟨by omega, ?_, add_mul_pow_lt hlt hj_spec.1, hj_spec.2⟩
      have hmul : u k + Classical.choose hex * p ^ (k + 1) =
          u k + Classical.choose hex * p ^ k * p := by ring
      exact hmul ▸ (add_mul_right_modEq_self (u k) _ p).trans hmod
  refine ⟨u, ⟨hu0, fun k ↦ (hinv k).2.2.1, fun k ↦ ?_, fun k ↦ (hinv k).2.2.2⟩, ?_⟩
  · rcases hinv k with ⟨hge, hmod, _, hdvd⟩
    have hcond : m₀ ≤ u k ∧ u k ≡ a [MOD p] ∧ p ^ (k + 1) ∣ g (u k) := ⟨hge, hmod, hdvd⟩
    have hu_succ : u (k + 1) = u k + Classical.choose
        ((existsUnique_linearLiftStep hp hlift hδ (Nat.le_add_left 1 k) hge hmod hdvd).2) *
        p ^ (k + 1) := dite_eq_left hcond
    exact hu_succ ▸ add_mul_right_modEq_self (u k) _ (p ^ (k + 1))
  · rintro u' ⟨hu'0, hu'lt, hu'mod, hu'dvd⟩; funext k; induction k with
    | zero => exact hu'0.trans hu0.symm
    | succ k ih =>
      rcases eq_add_div_mul_and_lt (ih ▸ hu'mod k) (hinv k).2.2.1 (hu'lt (k + 1)) with
        ⟨hu'_eq, hj'_lt⟩
      rcases hinv k with ⟨hge, hmod, _, hdvd⟩
      have hcond : m₀ ≤ u k ∧ u k ≡ a [MOD p] ∧ p ^ (k + 1) ∣ g (u k) := ⟨hge, hmod, hdvd⟩
      let hex := (existsUnique_linearLiftStep hp hlift hδ (Nat.le_add_left 1 k) hge hmod hdvd).2
      have hu_eq : u (k + 1) = u k + Classical.choose hex * p ^ (k + 1) := dite_eq_left hcond
      have hj_eq := (Classical.choose_spec hex).2 (u' (k + 1) / p ^ (k + 1))
        ⟨hj'_lt, hu'_eq ▸ hu'dvd (k + 1)⟩
      rw [hu'_eq, hu_eq, hj_eq]

private abbrev LinearLiftHyp (p : ℕ) (g : ℕ → ℕ) (m₀ a : ℕ) (δ : ℤ) : Prop :=
  p.Prime ∧ m₀ ≤ a ∧ a < p ∧ p ∣ g a ∧ IsLinearLift p g m₀ a δ ∧ ¬ ((p : ℤ) ∣ δ)

/-- The canonical lifting sequence $(u_k)_{k \ge 0}$ attached to $(p, g, m_0, a, \delta)$,
defaulting to the constant sequence $a$ when the lifting hypotheses are not satisfied. -/
noncomputable def linearLiftSeq (p : ℕ) (g : ℕ → ℕ) (m₀ a : ℕ) (δ : ℤ) : ℕ → ℕ := by
  classical
  exact if h : LinearLiftHyp p g m₀ a δ then
    Classical.choose
      (existsUnique_linearLiftSeq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  else fun _ ↦ a

/-- Specification of `linearLiftSeq`: initial value $u_0 = a$, strict bound $u_k < p^{k+1}$,
lifting compatibility $u_{k+1} \equiv u_k \pmod{p^{k+1}}$, divisibility $p^{k+1} \mid g(u_k)$, and
uniqueness. -/
theorem linearLiftSeq_spec {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ} {m₀ a : ℕ} {δ : ℤ}
    (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hroot : p ∣ g a)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ)) :
    let u := linearLiftSeq p g m₀ a δ
    u 0 = a ∧ (∀ k, u k < p ^ (k + 1)) ∧ (∀ k, u (k + 1) ≡ u k [MOD p ^ (k + 1)]) ∧
      (∀ k, p ^ (k + 1) ∣ g (u k)) ∧
      (∀ u' : ℕ → ℕ, (u' 0 = a ∧ (∀ k, u' k < p ^ (k + 1)) ∧
        (∀ k, u' (k + 1) ≡ u' k [MOD p ^ (k + 1)]) ∧ (∀ k, p ^ (k + 1) ∣ g (u' k))) → u' = u) := by
  have hcond : LinearLiftHyp p g m₀ a δ := ⟨hp, ha_ge, ha_lt, hroot, hlift, hδ⟩
  have heq : linearLiftSeq p g m₀ a δ = Classical.choose
      (existsUnique_linearLiftSeq hp ha_ge ha_lt hroot hlift hδ) := by
    unfold linearLiftSeq; exact dite_eq_left hcond
  have hspec := Classical.choose_spec (existsUnique_linearLiftSeq hp ha_ge ha_lt hroot hlift hδ)
  dsimp only; rw [heq]; exact ⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2.1, hspec.1.2.2.2, hspec.2⟩

/-- Explicit step characterization for `linearLiftSeq`: $u_{k+1} = u_k + j p^{k+1}$ for a digit
$j < p$ if and only if $p^{k+2} \mid g(u_k + j p^{k+1})$, if and only if
$(g(u_k)/p^{k+1}) + j \delta \equiv 0 \pmod{p}$. -/
theorem linearLiftSeq_succ_step {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ} {m₀ a : ℕ} {δ : ℤ}
    (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hroot : p ∣ g a)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ)) (k : ℕ) :
    let u := linearLiftSeq p g m₀ a δ
    m₀ ≤ u k ∧ u k ≡ a [MOD p] ∧ (∃ j < p, u (k + 1) = u k + j * p ^ (k + 1)) ∧
      (∀ j < p, u (k + 1) = u k + j * p ^ (k + 1) ↔ p ^ (k + 2) ∣ g (u k + j * p ^ (k + 1))) ∧
      (∀ j < p, u (k + 1) = u k + j * p ^ (k + 1) ↔
        ((g (u k) / p ^ (k + 1) : ℕ) : ℤ) + (j : ℤ) * δ ≡ 0 [ZMOD (p : ℤ)]) := by
  have hspec := linearLiftSeq_spec hp ha_ge ha_lt hroot hlift hδ
  set u := linearLiftSeq p g m₀ a δ
  have hge_mod : ∀ n, m₀ ≤ u n ∧ u n ≡ a [MOD p] := fun n ↦ by
    induction n with
    | zero => rw [hspec.1]; exact ⟨ha_ge, Nat.ModEq.refl a⟩
    | succ n ih =>
      have hmod := hspec.2.2.1 n
      have hmod_eq : u (n + 1) % p ^ (n + 1) = u n := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (hspec.2.1 n)] at hmod
      exact ⟨le_trans ih.1 (hmod_eq ▸ Nat.mod_le _ _), (hmod.of_dvd ⟨p ^ n, by ring⟩).trans ih.2⟩
  rcases hge_mod k with ⟨huk_ge, huk_mod⟩
  rcases eq_add_div_mul_and_lt (hspec.2.2.1 k) (hspec.2.1 k) (hspec.2.1 (k + 1)) with
    ⟨hu_decomp, hj₀_lt⟩
  have hstep := existsUnique_linearLiftStep hp hlift hδ (Nat.le_add_left 1 k)
    huk_ge huk_mod (hspec.2.2.2.1 k)
  rcases hstep.2 with ⟨_, _, huniq⟩
  have hdvd_iff : ∀ j < p, u (k + 1) = u k + j * p ^ (k + 1) ↔
      p ^ (k + 2) ∣ g (u k + j * p ^ (k + 1)) := fun j hj_lt ↦
    ⟨fun heq ↦ heq ▸ hspec.2.2.2.1 (k + 1), fun hdvd ↦ by
      have hj_eq : j = u (k + 1) / p ^ (k + 1) :=
        (huniq j ⟨hj_lt, hdvd⟩).trans (huniq _ ⟨hj₀_lt, hu_decomp ▸ hspec.2.2.2.1 (k + 1)⟩).symm
      exact hj_eq ▸ hu_decomp⟩
  exact ⟨huk_ge, huk_mod, ⟨u (k + 1) / p ^ (k + 1), hj₀_lt, hu_decomp⟩, hdvd_iff,
    fun j hj_lt ↦ (hdvd_iff j hj_lt).trans (hstep.1 j)⟩

/-- Valuation lower bound along the lifting branch: if $m \ge m_0$ satisfies
$m \equiv u_{k+1} \pmod{p^{k+2}}$, then $p^{k+2} \mid g(m)$ and $v_p(g(m)) \ge k + 2$. -/
theorem padicValNat_ge_of_modEq_linearLiftSeq {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ} {m₀ a : ℕ}
    {δ : ℤ} (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hg_pos : ∀ m ≥ m₀, g m ≠ 0) (hroot : p ∣ g a)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ)) {k m : ℕ} (hm : m₀ ≤ m)
    (hmod : m ≡ linearLiftSeq p g m₀ a δ (k + 1) [MOD p ^ (k + 2)]) :
    p ^ (k + 2) ∣ g m ∧ k + 2 ≤ padicValNat p (g m) := by
  have hspec := linearLiftSeq_spec hp ha_ge ha_lt hroot hlift hδ
  have hstep := linearLiftSeq_succ_step hp ha_ge ha_lt hroot hlift hδ (k + 1)
  have hg_mod := modEq_of_ge_of_modEq_linearLift hlift (by omega) hstep.1 hstep.2.1
    (hspec.2.1 (k + 1)) hmod
  have hdvd_m := (Nat.ModEq.dvd_iff hg_mod.symm (dvd_refl _)).mp (hspec.2.2.2.1 (k + 1))
  refine ⟨hdvd_m, ?_⟩
  rwa [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (hg_pos m hm)]

/-- Exact valuation off the lifting branch: if $m \ge m_0$ satisfies $m \equiv u_k \pmod{p^{k+1}}$
but $m \not\equiv u_{k+1} \pmod{p^{k+2}}$, then $v_p(g(m)) = k + 1$. -/
theorem padicValNat_eq_of_not_modEq_linearLiftSeq {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ} {m₀ a : ℕ}
    {δ : ℤ} (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hg_pos : ∀ m ≥ m₀, g m ≠ 0) (hroot : p ∣ g a)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ)) {k m : ℕ} (hm : m₀ ≤ m)
    (hmod_k : m ≡ linearLiftSeq p g m₀ a δ k [MOD p ^ (k + 1)])
    (hnot_mod : ¬ (m ≡ linearLiftSeq p g m₀ a δ (k + 1) [MOD p ^ (k + 2)])) :
    padicValNat p (g m) = k + 1 := by
  have hspec := linearLiftSeq_spec hp ha_ge ha_lt hroot hlift hδ
  have hstep_k := linearLiftSeq_succ_step hp ha_ge ha_lt hroot hlift hδ k
  set u := linearLiftSeq p g m₀ a δ
  have hg_mod_k := modEq_of_ge_of_modEq_linearLift hlift (Nat.le_add_left 1 k) hstep_k.1
    hstep_k.2.1 (hspec.2.1 k) hmod_k
  have hdvd_k := (Nat.ModEq.dvd_iff hg_mod_k.symm (dvd_refl _)).mp (hspec.2.2.2.1 k)
  refine padicValNat_eq_of_dvd_of_not_dvd hp.ne_one (hg_pos m hm) hdvd_k fun hdvd_succ ↦ ?_
  let r₂ := m % p ^ (k + 2); have hr₂_lt : r₂ < p ^ (k + 2) := Nat.mod_lt m (Nat.pow_pos hp.pos)
  have hm_r₂ : m ≡ r₂ [MOD p ^ (k + 2)] := (Nat.mod_modEq m (p ^ (k + 2))).symm
  have hr₂_uk : r₂ ≡ u k [MOD p ^ (k + 1)] := (hm_r₂.of_dvd ⟨p, by ring⟩).symm.trans hmod_k
  rcases eq_add_div_mul_and_lt hr₂_uk (hspec.2.1 k) hr₂_lt with ⟨hr₂_eq, hj_lt⟩
  have hr₂_ge : m₀ ≤ r₂ := hr₂_eq ▸ le_trans hstep_k.1 (Nat.le_add_right _ _)
  have hr₂_a : r₂ ≡ a [MOD p] := (hr₂_uk.of_dvd ⟨p ^ k, by ring⟩).trans hstep_k.2.1
  have hg_r₂ := modEq_of_ge_of_modEq_linearLift hlift (by omega) hr₂_ge hr₂_a hr₂_lt hm_r₂
  have hdvd_r₂ := hr₂_eq ▸ (Nat.ModEq.dvd_iff hg_r₂ (dvd_refl _)).mp hdvd_succ
  have hu_eq := ((hstep_k.2.2.2.1 (r₂ / p ^ (k + 1)) hj_lt).mpr hdvd_r₂).trans hr₂_eq.symm
  exact hnot_mod (hu_eq.symm ▸ hm_r₂)

private lemma nat_div_rem_of_modEq_base {d M b₀ c n : ℕ} (hd : 1 ≤ d) (hb₀ : b₀ < d)
    (hn_mod : n ≡ d * c + b₀ [MOD d * M]) : n = d * (n / d) + b₀ ∧ n / d ≡ c [MOD M] := by
  have hn_b₀ : n ≡ b₀ [MOD d] :=
    (hn_mod.of_dvd ⟨M, rfl⟩).trans (by rw [add_comm]; exact add_mul_modEq_self b₀ d c)
  have hn_rem : n % d = b₀ := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hb₀] at hn_b₀
  have hn_eq : n = d * (n / d) + b₀ := by
    have := Nat.mod_add_div n d; rw [hn_rem, add_comm] at this; exact this.symm
  have hmul_mod := Nat.ModEq.add_right_cancel' b₀ (hn_eq ▸ hn_mod)
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul_mod
  exact ⟨hn_eq, Nat.mul_left_cancel hd hmul_mod⟩

/-- General First-Order Linear-Lifting Simple-Branch Theorem: suppose
$v_p(s(d m + b_0)) = v_p(g(m))$ for all $m \ge m_0$ with $m \equiv a \pmod{p}$ and
$d m + b_0 \ge 1$, where $g$ satisfies a first-order linear lifting law with nonzero modulo-$p$
slope $\delta$. Then the valuation tree of $s$ rooted at $d a + b_0$ is a simple branch with unique
level-$k$ nonterminal vertex $d u_k + b_0$. -/
theorem isSimpleBranch_of_linearLift {s : ℕ → ℕ} {d p b₀ m₀ a : ℕ} {g : ℕ → ℕ} {δ : ℤ}
    (hd : 1 ≤ d) (hb₀ : b₀ < d) (hp : p.Prime)
    (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hg_pos : ∀ m ≥ m₀, g m ≠ 0) (hroot : p ∣ g a)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : ¬ ((p : ℤ) ∣ δ))
    (hs_val : ∀ m ≥ m₀, m ≡ a [MOD p] → 1 ≤ d * m + b₀ →
      padicValNat p (s (d * m + b₀)) = padicValNat p (g m)) :
    let u := linearLiftSeq p g m₀ a δ
    IsSimpleBranch s d p (d * a + b₀) ∧
      (∀ k, nonterminalVertices s d p (d * a + b₀) k = {d * u k + b₀}) ∧
      (∀ j₀ < p, ((g a / p : ℕ) : ℤ) + (j₀ : ℤ) * δ ≡ 0 [ZMOD (p : ℤ)] →
        nonterminalVertices s d p (d * a + b₀) 1 = {d * (a + j₀ * p) + b₀}) := by
  have hspec := linearLiftSeq_spec hp ha_ge ha_lt hroot hlift hδ
  set u := linearLiftSeq p g m₀ a δ; let w : ℕ → ℕ := fun k ↦ d * u k + b₀
  have hw0 : w 0 = (d * a + b₀) % (d * p) := by
    have hlt : d * a + b₀ < d * p := calc
      d * a + b₀ < d * a + d := Nat.add_lt_add_left hb₀ _
      _ = d * (a + 1) := by ring
      _ ≤ d * p := Nat.mul_le_mul_left d ha_lt
    simp [w, hspec.1, Nat.mod_eq_of_lt hlt]
  have hstep_w : ∀ k, ∃ j < p, w (k + 1) = w k + d * p ^ (k + 1) * j := fun k ↦ by
    rcases (linearLiftSeq_succ_step hp ha_ge ha_lt hroot hlift hδ k).2.2.1 with ⟨j, hj_lt, hu_eq⟩
    have hu_eq' : u (k + 1) = u k + j * p ^ (k + 1) := hu_eq
    exact ⟨j, hj_lt, by dsimp only [w]; rw [hu_eq']; ring⟩
  have hchild_val : ∀ k, ∀ j < p, w k + d * p ^ (k + 1) * j ≠ w (k + 1) →
      ∀ n ∈ congruenceClass d p (k + 1) (w k + d * p ^ (k + 1) * j),
        padicValNat p (s n) = k + 1 := by
    intro k j hj hne n hn; rcases mem_congruenceClass_iff.mp hn with ⟨hn1, hn_mod⟩
    have hstep_k := linearLiftSeq_succ_step hp ha_ge ha_lt hroot hlift hδ k
    have hrew_w : w k + d * p ^ (k + 1) * j = d * (u k + j * p ^ (k + 1)) + b₀ := by
      dsimp only [w]; ring
    rcases nat_div_rem_of_modEq_base hd hb₀ (hrew_w ▸ hn_mod) with ⟨hn_eq, hm_mod⟩
    let m := n / d; have hlt_child := add_mul_pow_lt (hspec.2.1 k) hj
    have hm_ge_child : u k + j * p ^ (k + 1) ≤ m := by
      have hrem : m % p ^ (k + 2) = u k + j * p ^ (k + 1) := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt_child] at hm_mod
      exact hrem ▸ Nat.mod_le m _
    have hm_ge : m₀ ≤ m := le_trans hstep_k.1 (le_trans (Nat.le_add_right _ _) hm_ge_child)
    have hm_uk : m ≡ u k [MOD p ^ (k + 1)] :=
      (hm_mod.of_dvd ⟨p, by ring⟩).trans (add_mul_right_modEq_self (u k) j (p ^ (k + 1)))
    have hm_a : m ≡ a [MOD p] := (hm_uk.of_dvd ⟨p ^ k, by ring⟩).trans hstep_k.2.1
    have hm_not : ¬ (m ≡ u (k + 1) [MOD p ^ (k + 2)]) := fun hm_u_succ ↦ by
      have h1 := hm_mod.symm.trans hm_u_succ
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_child, Nat.mod_eq_of_lt (hspec.2.1 (k + 1))] at h1
      exact hne (hrew_w.trans (by rw [h1]))
    rw [hn_eq, hs_val m hm_ge hm_a (hn_eq ▸ hn1)]
    exact padicValNat_eq_of_not_modEq_linearLiftSeq hp ha_ge ha_lt hg_pos hroot hlift hδ
      hm_ge hm_uk hm_not
  have hterm_w : ∀ k, ∀ j < p, w k + d * p ^ (k + 1) * j ≠ w (k + 1) →
      IsTerminalClass s d p (k + 1) (w k + d * p ^ (k + 1) * j) :=
    fun k j hj hne ↦ isTerminalClass_iff.mpr ⟨k + 1, hchild_val k j hj hne⟩
  have hnt_w : ∀ k, ¬ IsTerminalClass s d p k (w k) := by
    intro k ht_wk; rcases isTerminalClass_iff.mp ht_wk with ⟨v, hv⟩
    rcases hstep_w k with ⟨j₀, hj₀_lt, hw_succ⟩
    let j₁ := (j₀ + 1) % p; have hj₁_lt : j₁ < p := Nat.mod_lt _ hp.pos
    have hne₁ : w k + d * p ^ (k + 1) * j₁ ≠ w (k + 1) := fun heq ↦ by
      have hj_eq : (j₀ + 1) % p = j₀ := Nat.mul_left_cancel (Nat.mul_pos hd (Nat.pow_pos hp.pos))
        (Nat.add_left_cancel (heq.trans hw_succ))
      have h2 : j₀ + 1 ≡ j₀ [MOD p] := by rw [Nat.ModEq, hj_eq, Nat.mod_eq_of_lt hj₀_lt]
      have h3 : 1 ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' j₀ (by simpa [add_comm] using h2)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, Nat.zero_mod] at h3; omega
    rcases congruenceClass_nonempty hd hp.pos (k + 1) (w k + d * p ^ (k + 1) * j₁) with ⟨n₁, hn₁⟩
    have hn₁_parent : n₁ ∈ congruenceClass d p k (w k) := by
      rw [congruenceClass_eq_biUnion_children d hp.pos k (w k)]
      exact Set.mem_biUnion (Finset.mem_range.mpr hj₁_lt) hn₁
    have hv_eq : v = k + 1 := (hv n₁ hn₁_parent).symm.trans (hchild_val k j₁ hj₁_lt hne₁ n₁ hn₁)
    have hstep_k1 := linearLiftSeq_succ_step hp ha_ge ha_lt hroot hlift hδ (k + 1)
    let m_on := u (k + 1) + p ^ (k + 2)
    have hm_on_ge : m₀ ≤ m_on := le_trans hstep_k1.1 (Nat.le_add_right _ _)
    have hm_on_u : m_on ≡ u (k + 1) [MOD p ^ (k + 2)] := by
      simpa only [m_on, mul_one] using add_mul_modEq_self (u (k + 1)) (p ^ (k + 2)) 1
    have hm_on_a : m_on ≡ a [MOD p] := (hm_on_u.of_dvd ⟨p ^ (k + 1), by ring⟩).trans hstep_k1.2.1
    have hval_on := (padicValNat_ge_of_modEq_linearLiftSeq hp ha_ge ha_lt hg_pos hroot hlift hδ
      hm_on_ge hm_on_u).2
    have hp_pos_pow : 0 < p ^ (k + 2) := Nat.pow_pos hp.pos
    have hn_on_pos : 1 ≤ d * m_on + b₀ := le_trans hd
      (le_trans (Nat.le_mul_of_pos_right d (by dsimp only [m_on]; omega)) (Nat.le_add_right _ _))
    have hm_on_uk : m_on ≡ u k [MOD p ^ (k + 1)] :=
      (hm_on_u.of_dvd ⟨p, by ring⟩).trans (hspec.2.2.1 k)
    have hn_on_mem : d * m_on + b₀ ∈ congruenceClass d p k (w k) :=
      mem_congruenceClass_iff.mpr ⟨hn_on_pos, (Nat.ModEq.mul_left' d hm_on_uk).add_right b₀⟩
    have hv_on := hv (d * m_on + b₀) hn_on_mem
    rw [hs_val m_on hm_on_ge hm_on_a hn_on_pos, hv_eq] at hv_on; omega
  have hnt_eq := nonterminalVertices_eq_singleton_of_unique_seq hw0 hstep_w hnt_w hterm_w
  refine ⟨isSimpleBranch_of_unique_nonterminal_seq hw0 hstep_w hnt_w hterm_w, hnt_eq,
    fun j₀ hj₀_lt hj₀_cong ↦ ?_⟩
  have hstep0 : u 1 = u 0 + j₀ * p ^ 1 ↔
      ((g (u 0) / p ^ 1 : ℕ) : ℤ) + (j₀ : ℤ) * δ ≡ 0 [ZMOD (p : ℤ)] :=
    (linearLiftSeq_succ_step hp ha_ge ha_lt hroot hlift hδ 0).2.2.2.2 j₀ hj₀_lt
  rw [hspec.1, pow_one] at hstep0; rw [hnt_eq 1]; simp [w, hstep0.mpr hj₀_cong]

/-- Zero-slope termination: if $p \mid \delta$ and $v_p(g(a)) = 1$, then $v_p(g(a + j p)) = 1$ for
every $j \in \mathbb{N}$. -/
theorem padicValNat_eq_one_of_linearLift_zero_slope {p : ℕ} (hp : p.Prime) {g : ℕ → ℕ}
    {m₀ a : ℕ} {δ : ℤ} (ha_ge : m₀ ≤ a) (hg_pos : ∀ m ≥ m₀, g m ≠ 0)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : (p : ℤ) ∣ δ) (hval : padicValNat p (g a) = 1) (j : ℕ) :
    padicValNat p (g (a + j * p)) = 1 := by
  have hl := hlift 1 (le_refl 1) a ha_ge (Nat.ModEq.refl a) j
  rw [pow_one, Int.modEq_iff_dvd] at hl
  have hrhs_dvd : (p : ℤ) ^ 2 ∣ (j : ℤ) * δ * (p : ℤ) := by
    rcases hδ with ⟨c, rfl⟩; exact ⟨(j : ℤ) * c, by ring⟩
  have hsub_dvd : (p : ℤ) ^ 2 ∣ (g (a + j * p) : ℤ) - (g a : ℤ) := by
    simpa using dvd_sub hrhs_dvd hl
  have hmod_p2 : g (a + j * p) ≡ g a [MOD p ^ 2] :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hsub_dvd))
  have hdvd_ga : p ^ 1 ∣ g a := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (hg_pos a ha_ge), ← Nat.padicValNat_def]; omega
  have hnot_dvd_ga : ¬ (p ^ 2 ∣ g a) := fun hdvd2 ↦ by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (hg_pos a ha_ge), ← Nat.padicValNat_def] at hdvd2
    omega
  exact padicValNat_eq_of_dvd_of_not_dvd hp.ne_one (hg_pos (a + j * p) (by omega))
    ((Nat.ModEq.dvd_iff (hmod_p2.of_dvd ⟨p, by ring⟩).symm (dvd_refl _)).mp hdvd_ga)
    fun hdvd2 ↦ hnot_dvd_ga ((Nat.ModEq.dvd_iff hmod_p2 (dvd_refl _)).mp hdvd2)

/-- If $p \mid \delta$ and $v_p(g(a)) = 1$, then the root congruence class at depth $0$ is already
terminal with constant valuation $1$. -/
theorem isTerminalClass_zero_of_linearLift_zero_slope {s : ℕ → ℕ} {d p b₀ m₀ a : ℕ} {g : ℕ → ℕ}
    {δ : ℤ} (hd : 1 ≤ d) (hb₀ : b₀ < d) (hp : p.Prime)
    (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hg_pos : ∀ m ≥ m₀, g m ≠ 0)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : (p : ℤ) ∣ δ) (hval : padicValNat p (g a) = 1)
    (hs_val : ∀ m ≥ m₀, m ≡ a [MOD p] → 1 ≤ d * m + b₀ →
      padicValNat p (s (d * m + b₀)) = padicValNat p (g m)) :
    IsTerminalClass s d p 0 (d * a + b₀) := by
  refine isTerminalClass_iff.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [mem_congruenceClass_iff, zero_add, pow_one] at hn
  rcases nat_div_rem_of_modEq_base hd hb₀ hn.2 with ⟨hn_eq, hm_a⟩
  let m := n / d; have hm_rem : m % p = a := by rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt] at hm_a
  have hm_eq : m = a + (m / p) * p := by
    have := Nat.mod_add_div m p; rw [hm_rem, mul_comm] at this; exact this.symm
  have hm_ge : m₀ ≤ m := hm_eq ▸ le_trans ha_ge (Nat.le_add_right _ _)
  rw [hn_eq, hs_val m hm_ge hm_a (hn_eq ▸ hn.1), hm_eq]
  exact padicValNat_eq_one_of_linearLift_zero_slope hp ha_ge hg_pos hlift hδ hval (m / p)

/-- Under the zero-slope condition $p \mid \delta$ with $v_p(g(a)) = 1$, the valuation tree rooted
at $d a + b_0$ is not a simple branch. -/
theorem not_isSimpleBranch_of_linearLift_zero_slope {s : ℕ → ℕ} {d p b₀ m₀ a : ℕ} {g : ℕ → ℕ}
    {δ : ℤ} (hd : 1 ≤ d) (hb₀ : b₀ < d) (hp : p.Prime)
    (ha_ge : m₀ ≤ a) (ha_lt : a < p) (hg_pos : ∀ m ≥ m₀, g m ≠ 0)
    (hlift : ∀ r ≥ 1, ∀ m ≥ m₀, m ≡ a [MOD p] → ∀ j : ℕ,
      (g (m + j * p ^ r) : ℤ) - (g m : ℤ) ≡ (j : ℤ) * δ * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hδ : (p : ℤ) ∣ δ) (hval : padicValNat p (g a) = 1)
    (hs_val : ∀ m ≥ m₀, m ≡ a [MOD p] → 1 ≤ d * m + b₀ →
      padicValNat p (s (d * m + b₀)) = padicValNat p (g m)) :
    ¬ IsSimpleBranch s d p (d * a + b₀) :=
  not_isSimpleBranch_of_isTerminalClass_zero
    (isTerminalClass_zero_of_linearLift_zero_slope hd hb₀ hp ha_ge ha_lt hg_pos hlift hδ hval
      hs_val)

/-! ### Worked examples at $p = 3$ -/

/-- The identity sequence $s(n) = n$ at period $d = 1$, prime $p = 3$, and root residue $r = 3$
forms a simple branch in its $3$-adic valuation tree. -/
theorem isSimpleBranch_id_three : IsSimpleBranch id 1 3 3 := by
  refine isSimpleBranch_of_modEq (by decide : 0 ≡ 3 [MOD 1 * 3])
    (isSimpleBranch_of_unique_nonterminal_seq (w := fun _ ↦ 0) (by simp)
      (fun _ ↦ ⟨0, by omega, by simp⟩) (fun k ht ↦ ?_) (fun k j hj hne ↦ ?_))
  · rcases isTerminalClass_iff.mp ht with ⟨v, hv⟩
    have hm1 : 3 ^ (k + 1) ∈ congruenceClass 1 3 k 0 := mem_congruenceClass_iff.mpr
      ⟨Nat.pow_pos (by omega), by rw [one_mul]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)⟩
    have hm2 : 3 ^ (k + 2) ∈ congruenceClass 1 3 k 0 := mem_congruenceClass_iff.mpr
      ⟨Nat.pow_pos (by omega), by rw [one_mul]; exact Nat.modEq_zero_iff_dvd.mpr ⟨3, by ring⟩⟩
    have hv1 := hv (3 ^ (k + 1)) hm1; have hv2 := hv (3 ^ (k + 2)) hm2
    rw [id, Nat.padicValNat_def, multiplicity_base_pow (by omega)] at hv1 hv2; omega
  · simp only [zero_add, one_mul, ne_eq] at hne ⊢
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hne (by simp [hj0])
    refine isTerminalClass_iff.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    rw [mem_congruenceClass_iff, one_mul] at hn
    have hdvd_k := (Nat.ModEq.dvd_iff (hn.2.of_dvd ⟨3, by ring⟩).symm (dvd_refl _)).mp ⟨j, rfl⟩
    refine padicValNat_eq_of_dvd_of_not_dvd (by omega) (Nat.ne_of_gt hn.1) hdvd_k fun hdvd2 ↦ ?_
    have hmod0 := hn.2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd2)
    have hpow : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := by ring
    rw [hpow, Nat.ModEq, Nat.mul_mod_mul_left, Nat.zero_mod] at hmod0
    rcases mul_eq_zero.mp hmod0 with hpow0 | hj0
    · exact absurd hpow0 (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    · rw [Nat.mod_eq_of_lt hj] at hj0; omega

/-- The sequence $s(n) = n + 1$ at $d = 1$, $p = 3$, and root residue $a = 2$ forms a simple
branch, illustrating `isSimpleBranch_of_linearLift`. -/
theorem isSimpleBranch_add_one_three : IsSimpleBranch (fun n ↦ n + 1) 1 3 2 := by
  simpa using (isSimpleBranch_of_linearLift (s := fun n ↦ n + 1) (d := 1) (p := 3) (b₀ := 0)
    (m₀ := 0) (a := 2) (g := fun m ↦ m + 1) (δ := 1) (le_refl 1) (by omega) (by decide)
    (Nat.zero_le 2) (by omega) (fun _ _ ↦ by omega) (by decide)
    (fun r _ m _ _ j ↦ by
      push_cast
      have heq : (m : ℤ) + (j : ℤ) * 3 ^ r + 1 - ((m : ℤ) + 1) = (j : ℤ) * 1 * 3 ^ r := by ring
      rw [heq]) (by decide) (fun _ _ _ _ ↦ by simp)).1

/-- The constant sequence $s(n) = 3$ is terminal at depth $0$ for $d = 1$, $p = 3$, $r = 3$. -/
theorem isTerminalClass_const_three : IsTerminalClass (fun _ ↦ 3) 1 3 0 3 :=
  isTerminalClass_iff.mpr ⟨padicValNat 3 3, fun _ _ ↦ rfl⟩

/-- The constant sequence $s(n) = 3$ does not form a simple branch at $d = 1$, $p = 3$, $r = 3$. -/
theorem not_isSimpleBranch_const_three : ¬ IsSimpleBranch (fun _ ↦ 3) 1 3 3 :=
  not_isSimpleBranch_of_isTerminalClass_zero isTerminalClass_const_three

end Padic
