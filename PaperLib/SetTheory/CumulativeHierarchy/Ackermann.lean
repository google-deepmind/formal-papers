module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Ackermann's Binary Coding of Hereditarily Finite Sets

Stage $\omega$ of the von Neumann cumulative hierarchy, $V_\omega = \bigcup_{k \in \mathbb{N}} V_k$,
consists of all ZFC sets of finite ordinal rank. This module formalizes Wilhelm Ackermann's 1937
binary coding $\mathrm{ack} : \mathbb{N} \to V$, which sends each natural number $m$ by strong
recursion to the set of codes of positions where the binary expansion of $m$ has a $1$-bit, and
establishes that $\mathrm{ack}$ restricts to bijections $\{0, \dots, t_k - 1\} \xrightarrow{\sim}
V_k$ at every finite stage and an isomorphism of binary structures
$(\mathbb{N}, \mathrm{bit}) \xrightarrow{\sim} (V_\omega, \in)$.

## Main declarations

* `ZFSet.ackermannTower`: the finite-stage tower sequence $t_0 = 0$, $t_{k + 1} = 2^{t_k}$, together
  with `ZFSet.ackermannTower_eq_iterate`, `ZFSet.ackermannTower_strictMono`, and
  `ZFSet.lt_ackermannTower_succ`.
* `ZFSet.ackermann`: Ackermann's coding map $\mathrm{ack} : \mathbb{N} \to \mathrm{ZFSet}$, defined
  by strong recursion on $m \in \mathbb{N}$.
* `ZFSet.mem_ackermann_iff`, `ZFSet.ackermann_injective`, `ZFSet.ackermann_inj`,
  `ZFSet.ackermann_mem_ackermann_iff`, `ZFSet.ackermann_subset_ackermann_iff`: unbounded bit
  characterization of membership, injectivity, bit-membership equivalence, and bitwise-conjunction
  characterization of inclusion.
* `ZFSet.ackermann_zero`, `ZFSet.ackermann_one`, `ZFSet.ackermann_two`, `ZFSet.ackermann_three`,
  `ZFSet.ackermann_two_pow`, `ZFSet.ackermann_lor`, `ZFSet.ackermann_land`: concrete evaluations and
  bitwise set-algebra homomorphisms sending $0$ to $\emptyset$, $2^n$ to $\{\mathrm{ack}(n)\}$,
  bitwise disjunction to union, and bitwise conjunction to intersection.
* `ZFSet.ackermann_mem_vonNeumann_natCast_iff`, `ZFSet.mem_vonNeumann_natCast_iff_exists_ackermann`,
  `ZFSet.ackermann_mem_vonNeumann_omega0`, `ZFSet.ackermann_ne_vonNeumann_omega0`,
  `ZFSet.mem_vonNeumann_omega0_iff_exists_ackermann`: exact finite-stage stratification
  $\mathrm{ack}(n) \in V_k \iff n < t_k$ and image identification $\mathrm{ack}(\mathbb{N}) =
  V_\omega$.
* `ZFSet.ackermannStageEquiv`, `ZFSet.natCard_vonNeumann_natCast`, `ZFSet.ackermannEquiv`,
  `ZFSet.ackermannRelIso`: canonical bijections $\mathrm{Fin}(t_k) \simeq V_k$ (giving
  $|V_k| = t_k$), $\mathbb{N} \simeq V_\omega$, and the relational isomorphism
  $(\mathbb{N}, \mathrm{bit}) \simeq_r (V_\omega, \in)$.

## Source correspondence

* `def:ackermann_coding` (`ZFSet.ackermannTower`, `ZFSet.ackermannTower_def`,
  `ZFSet.ackermannTower_zero`, `ZFSet.ackermannTower_succ`, `ZFSet.ackermannTower_one`,
  `ZFSet.ackermannTower_two`, `ZFSet.ackermannTower_three`, `ZFSet.ackermannTower_eq_iterate`,
  `ZFSet.ackermannTower_strictMono`, `ZFSet.ackermannTower_injective`,
  `ZFSet.lt_ackermannTower_succ`, `ZFSet.ackermann`, `ZFSet.ackermann_def`)
* `thm:ackermann_bijection` (`ZFSet.mem_ackermann_iff`, `ZFSet.ackermann_injective`,
  `ZFSet.ackermann_inj`, `ZFSet.ackermann_mem_ackermann_iff`,
  `ZFSet.ackermann_subset_ackermann_iff`, `ZFSet.ackermann_zero`, `ZFSet.ackermann_one`,
  `ZFSet.ackermann_two`, `ZFSet.ackermann_three`, `ZFSet.ackermann_two_pow`,
  `ZFSet.ackermann_lor`, `ZFSet.ackermann_land`, `ZFSet.ackermann_mem_vonNeumann_natCast_iff`,
  `ZFSet.mem_vonNeumann_natCast_iff_exists_ackermann`, `ZFSet.ackermann_mem_vonNeumann_omega0`,
  `ZFSet.ackermann_ne_vonNeumann_omega0`, `ZFSet.mem_vonNeumann_omega0_iff_exists_ackermann`,
  `ZFSet.ackermannStageEquiv`, `ZFSet.ackermannStageEquiv_def`,
  `ZFSet.ackermannStageEquiv_apply`, `ZFSet.ackermannStageEquiv_apply_coe`,
  `ZFSet.ackermann_ackermannStageEquiv_symm`, `ZFSet.natCard_vonNeumann_natCast`,
  `ZFSet.ackermannEquiv`, `ZFSet.ackermannEquiv_def`, `ZFSet.ackermannEquiv_apply`,
  `ZFSet.ackermannEquiv_apply_coe`, `ZFSet.ackermann_ackermannEquiv_symm`,
  `ZFSet.ackermannRelIso`, `ZFSet.ackermannRelIso_def`, `ZFSet.ackermannRelIso_apply`)
-/

public section

universe u

namespace ZFSet

/-! ### Iterated powers of two and Ackermann's coding map -/

/-- The finite-stage tower sequence $t_0 = 0$, $t_{k + 1} = 2^{t_k}$ counting elements of finite
von Neumann stages $V_k$. -/
@[expose]
def ackermannTower : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ ackermannTower k

/-- Definitional recursion equation for `ackermannTower`. -/
theorem ackermannTower_def (k : ℕ) :
    ackermannTower k = match k with
      | 0 => 0
      | k + 1 => 2 ^ ackermannTower k :=
  ackermannTower.eq_def k

/-- Base value of the finite-stage tower: $t_0 = 0$. -/
@[simp, grind =]
theorem ackermannTower_zero : ackermannTower 0 = 0 :=
  rfl

/-- Successor step of the finite-stage tower: $t_{k + 1} = 2^{t_k}$. -/
@[simp, grind =]
theorem ackermannTower_succ (k : ℕ) : ackermannTower (k + 1) = 2 ^ ackermannTower k :=
  rfl

/-- Evaluation of the finite-stage tower at $k = 1$: $t_1 = 1$. -/
theorem ackermannTower_one : ackermannTower 1 = 1 :=
  rfl

/-- Evaluation of the finite-stage tower at $k = 2$: $t_2 = 2$. -/
theorem ackermannTower_two : ackermannTower 2 = 2 :=
  rfl

/-- Evaluation of the finite-stage tower at $k = 3$: $t_3 = 4$. -/
theorem ackermannTower_three : ackermannTower 3 = 4 :=
  rfl

/-- `ackermannTower k` equals the $k$-fold iterate of $m \mapsto 2^m$ applied to $0$. -/
theorem ackermannTower_eq_iterate (k : ℕ) : ackermannTower k = (2 ^ ·)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ackermannTower_succ, ih, Function.iterate_succ_apply']

/-- The tower sequence $k \mapsto t_k$ is strictly increasing on $\mathbb{N}$. -/
theorem ackermannTower_strictMono : StrictMono ackermannTower :=
  strictMono_nat_of_lt_succ fun k ↦ (ackermannTower k).lt_two_pow_self

/-- The tower sequence $k \mapsto t_k$ is injective. -/
theorem ackermannTower_injective : Function.Injective ackermannTower :=
  ackermannTower_strictMono.injective

@[simp]
theorem ackermannTower_lt_ackermannTower_iff {j k : ℕ} :
    ackermannTower j < ackermannTower k ↔ j < k :=
  ackermannTower_strictMono.lt_iff_lt

@[simp]
theorem ackermannTower_le_ackermannTower_iff {j k : ℕ} :
    ackermannTower j ≤ ackermannTower k ↔ j ≤ k :=
  ackermannTower_strictMono.le_iff_le

@[simp]
theorem ackermannTower_inj {j k : ℕ} : ackermannTower j = ackermannTower k ↔ j = k :=
  ackermannTower_injective.eq_iff

/-- Every natural number $n$ is strictly bounded by $t_{n + 1}$. -/
theorem lt_ackermannTower_succ (n : ℕ) : n < ackermannTower (n + 1) :=
  (Nat.lt_succ_self n).trans_le (ackermannTower_strictMono.id_le (n + 1))

/-- Ackermann's binary coding map $\mathrm{ack} : \mathbb{N} \to V$, sending each $m \in \mathbb{N}$
by strong recursion to $\{\mathrm{ack}(n) \mid n < m \text{ and } \mathrm{bit}(m, n) = 1\}$. -/
noncomputable def ackermann (m : ℕ) : ZFSet.{u} :=
  ZFSet.range (fun k : ULift.{u} {n : ℕ // n < m ∧ m.testBit n = true} ↦ ackermann k.down.val)
termination_by m
decreasing_by exact k.down.property.1

/-- Definitional unfolding of `ackermann` as the range over set binary bit positions below `m`. -/
theorem ackermann_def (m : ℕ) :
    ackermann.{u} m =
      ZFSet.range (fun k : ULift.{u} {n : ℕ // n < m ∧ m.testBit n = true} ↦
        ackermann.{u} k.down.val) := by
  rw [ackermann]

/-! ### Bit-membership equivalence, injectivity, and bitwise Boolean homomorphisms -/

private lemma lt_of_testBit_eq_true {m n : ℕ} (h : m.testBit n = true) : n < m :=
  Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h)

/-- Unbounded bit characterization of membership in `ackermann m`: a set `y` belongs to
`ackermann m` if and only if `y = ackermann n` for some bit position `n` with
`m.testBit n = true`. -/
@[simp, grind =]
theorem mem_ackermann_iff {m : ℕ} {y : ZFSet.{u}} :
    y ∈ ackermann.{u} m ↔ ∃ n : ℕ, m.testBit n = true ∧ ackermann.{u} n = y := by
  rw [ackermann_def, mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.down.val, k.down.property.2, hk⟩,
    fun ⟨n, hn, hy⟩ ↦ ⟨ULift.up ⟨n, lt_of_testBit_eq_true hn, hn⟩, hy⟩⟩

/-- Ackermann's coding map $\mathrm{ack} : \mathbb{N} \to \mathrm{ZFSet}$ is injective. -/
theorem ackermann_injective : Function.Injective ackermann.{u} := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hnm
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Bool.eq_iff_iff]
    constructor <;> intro hk
    · have hmem : ackermann.{u} k ∈ ackermann.{u} m :=
        hnm ▸ mem_ackermann_iff.2 ⟨k, hk, rfl⟩
      obtain ⟨j, hj, hjk⟩ := mem_ackermann_iff.1 hmem
      exact ih k (lt_of_testBit_eq_true hk) hjk.symm ▸ hj
    · have hmem : ackermann.{u} k ∈ ackermann.{u} n :=
        hnm.symm ▸ mem_ackermann_iff.2 ⟨k, hk, rfl⟩
      obtain ⟨j, hj, hjk⟩ := mem_ackermann_iff.1 hmem
      exact ih j (lt_of_testBit_eq_true hj) hjk ▸ hj

/-- Equality of Ackermann codes reduces to equality of natural numbers. -/
@[simp]
theorem ackermann_inj {m n : ℕ} : ackermann.{u} m = ackermann.{u} n ↔ m = n :=
  ackermann_injective.eq_iff

/-- Ackermann's coding map intertwines binary bit testing with set membership:
$\mathrm{ack}(n) \in \mathrm{ack}(m) \iff \mathrm{bit}(m, n) = 1$. -/
@[simp high, grind =]
theorem ackermann_mem_ackermann_iff {m n : ℕ} :
    ackermann.{u} n ∈ ackermann.{u} m ↔ m.testBit n = true := by
  simp [mem_ackermann_iff]

/-- Inclusion between Ackermann codes corresponds to bitwise conjunction absorption:
$\mathrm{ack}(n) \subseteq \mathrm{ack}(m) \iff (n \mathbin{\&} m) = n$. -/
@[simp]
theorem ackermann_subset_ackermann_iff {m n : ℕ} :
    ackermann.{u} n ⊆ ackermann.{u} m ↔ n &&& m = n := by
  rw [subset_def, Nat.eq_iff_testBit_eq]
  refine ⟨fun h k ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [Nat.testBit_and]
    cases hnk : n.testBit k
    · rfl
    · have hmk : m.testBit k = true :=
        ackermann_mem_ackermann_iff.1 (h (ackermann_mem_ackermann_iff.2 hnk))
      rw [hmk]
      rfl
  · obtain ⟨k, hnk, rfl⟩ := mem_ackermann_iff.1 hy
    rw [ackermann_mem_ackermann_iff]
    have hk := h k
    rw [Nat.testBit_and, hnk, Bool.true_and] at hk
    exact hk

/-- Ackermann's code of $0$ is the empty set $\emptyset$. -/
@[simp]
theorem ackermann_zero : ackermann.{u} 0 = ∅ := by
  ext y
  simp [mem_ackermann_iff]

/-- Ackermann's code of $1$ is the singleton $\{\emptyset\}$. -/
@[simp]
theorem ackermann_one : ackermann.{u} 1 = {∅} := by
  ext y
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero, @eq_comm ZFSet]

/-- Ackermann's code of $2^n$ is the singleton $\{\mathrm{ack}(n)\}$. -/
@[simp]
theorem ackermann_two_pow (n : ℕ) : ackermann.{u} (2 ^ n) = {ackermann.{u} n} := by
  ext y
  simp [Nat.testBit_two_pow, @eq_comm ZFSet]

/-- Ackermann's coding map sends bitwise disjunction $m \mathbin{|} n$ to binary union
$\mathrm{ack}(m) \cup \mathrm{ack}(n)$. -/
@[simp]
theorem ackermann_lor (m n : ℕ) : ackermann.{u} (m ||| n) = ackermann.{u} m ∪ ackermann.{u} n := by
  ext y
  simp [mem_ackermann_iff, or_and_right, exists_or]

/-- Ackermann's coding map sends bitwise conjunction $m \mathbin{\&} n$ to binary intersection
$\mathrm{ack}(m) \cap \mathrm{ack}(n)$. -/
@[simp]
theorem ackermann_land (m n : ℕ) : ackermann.{u} (m &&& n) = ackermann.{u} m ∩ ackermann.{u} n := by
  ext y
  simp only [mem_ackermann_iff, mem_inter, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨fun ⟨k, ⟨hmk, hnk⟩, hk⟩ ↦ ⟨⟨k, hmk, hk⟩, ⟨k, hnk, hk⟩⟩, ?_⟩
  rintro ⟨⟨k₁, hmk₁, rfl⟩, ⟨k₂, hnk₂, hk⟩⟩
  obtain rfl := ackermann_injective hk
  exact ⟨k₂, ⟨hmk₁, hnk₂⟩, rfl⟩

/-- Ackermann's code of $2$ is $\{\{\emptyset\}\}$. -/
theorem ackermann_two : ackermann.{u} 2 = {{∅}} := by
  simpa using ackermann_two_pow.{u} 1

/-- Ackermann's code of $3$ is the two-element set $\{\emptyset, \{\emptyset\}\}$. -/
theorem ackermann_three : ackermann.{u} 3 = {∅, {∅}} := by
  have h3 : (3 : ℕ) = 1 ||| 2 ^ 1 := rfl
  rw [h3, ackermann_lor, ackermann_one, ackermann_two_pow, ackermann_one, ← insert_eq]

/-! ### Finite-stage stratification and bijections onto $V_k$ and $V_\omega$ -/

private lemma testBit_lt_iff_lt_two_pow {n t : ℕ} :
    (∀ j : ℕ, n.testBit j = true → j < t) ↔ n < 2 ^ t := by
  refine ⟨fun h ↦ Nat.lt_pow_two_of_testBit n fun j hj ↦ ?_, fun hn j hj ↦ ?_⟩
  · exact Bool.eq_false_iff.2 fun hnj ↦ hj.not_gt (h j hnj)
  · by_contra! htj
    have hlt : n < 2 ^ j := hn.trans_le (Nat.pow_le_pow_right (by omega) htj)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hlt).symm.trans hj)

private lemma testBit_foldr_or_two_pow (l : List ℕ) (i : ℕ) :
    (l.foldr (fun j acc ↦ 2 ^ j ||| acc) 0).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp
  | cons a s ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, ih, List.mem_cons]
    cases eq_or_ne a i with
    | inl h => subst h; simp
    | inr h => simp [h, h.symm]

/-- Exact finite-stage stratification of Ackermann codes: $\mathrm{ack}(n) \in V_k$ if and only if
$n < t_k$. -/
@[simp]
theorem ackermann_mem_vonNeumann_natCast_iff {n k : ℕ} :
    ackermann.{u} n ∈ V_ (k : Ordinal.{u}) ↔ n < ackermannTower k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one, vonNeumann_add_one, mem_powerset, ackermannTower_succ,
      ← testBit_lt_iff_lt_two_pow, subset_def]
    refine ⟨fun h j hj ↦ (ih (n := j)).1 (h (ackermann_mem_ackermann_iff.2 hj)), fun h y hy ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_ackermann_iff.1 hy
    exact (ih (n := j)).2 (h j hj)

/-- Every element of the finite von Neumann stage $V_k$ is the Ackermann code of some natural
number $n < t_k$. -/
theorem mem_vonNeumann_natCast_iff_exists_ackermann {k : ℕ} {x : ZFSet.{u}} :
    x ∈ V_ (k : Ordinal.{u}) ↔ ∃ n < ackermannTower k, ackermann.{u} n = x := by
  refine ⟨?_, fun ⟨n, hn, hnx⟩ ↦ hnx ▸ ackermann_mem_vonNeumann_natCast_iff.2 hn⟩
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    classical
    rw [Nat.cast_add_one, vonNeumann_add_one, mem_powerset]
    intro hx
    let l : List ℕ := (List.range (ackermannTower k)).filter fun j ↦ decide (ackermann.{u} j ∈ x)
    let n : ℕ := l.foldr (fun j acc ↦ 2 ^ j ||| acc) 0
    refine ⟨n, ?_, ?_⟩
    · rw [ackermannTower_succ, ← testBit_lt_iff_lt_two_pow]
      intro j hj
      rw [testBit_foldr_or_two_pow, decide_eq_true_eq, List.mem_filter, List.mem_range] at hj
      exact hj.1
    · ext y
      rw [mem_ackermann_iff]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨j, hj, rfl⟩
        rw [testBit_foldr_or_two_pow, decide_eq_true_eq, List.mem_filter, decide_eq_true_eq] at hj
        exact hj.2
      · obtain ⟨j, hj, rfl⟩ := ih (hx hy)
        refine ⟨j, ?_, rfl⟩
        rw [testBit_foldr_or_two_pow, decide_eq_true_eq, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨hj, hy⟩

/-- Every Ackermann code $\mathrm{ack}(n)$ belongs to $V_\omega$. -/
@[simp]
theorem ackermann_mem_vonNeumann_omega0 (n : ℕ) : ackermann.{u} n ∈ V_ Ordinal.omega0 :=
  vonNeumann_subset_of_le (Ordinal.natCast_lt_omega0 (n + 1)).le
    (ackermann_mem_vonNeumann_natCast_iff.2 (lt_ackermannTower_succ n))

/-- No Ackermann code equals $V_\omega$ itself, witnessing that
$\mathrm{ack}(\mathbb{N}) = V_\omega$ is a proper subset of $\mathrm{ZFSet}$. -/
@[simp]
theorem ackermann_ne_vonNeumann_omega0 (n : ℕ) : ackermann.{u} n ≠ V_ Ordinal.omega0 :=
  fun h ↦ mem_irrefl (V_ (Ordinal.omega0 : Ordinal.{u})) (h ▸ ackermann_mem_vonNeumann_omega0 n)

/-- Stage $V_\omega$ is precisely the range of Ackermann's coding map $\mathrm{ack} : \mathbb{N}
\to \mathrm{ZFSet}$. -/
theorem mem_vonNeumann_omega0_iff_exists_ackermann {x : ZFSet.{u}} :
    x ∈ V_ Ordinal.omega0 ↔ ∃ n : ℕ, ackermann.{u} n = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hnx⟩ ↦ hnx ▸ ackermann_mem_vonNeumann_omega0 n⟩
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (mem_vonNeumann.1 hx)
  have hxk : x ∈ V_ ((k + 1 : ℕ) : Ordinal.{u}) := by
    rw [mem_vonNeumann, hk, Nat.cast_add_one]
    exact Order.lt_add_one_iff.2 le_rfl
  exact (mem_vonNeumann_natCast_iff_exists_ackermann.1 hxk).imp fun n hn ↦ hn.2

/-- Canonical bijection $\{0, \dots, t_k - 1\} \xrightarrow{\sim} V_k$ induced by restricting
Ackermann's coding map to $\mathrm{Fin}(t_k)$. -/
noncomputable def ackermannStageEquiv (k : ℕ) :
    Fin (ackermannTower k) ≃ V_ (k : Ordinal.{u}) :=
  Equiv.ofBijective
    (fun i ↦ ⟨ackermann.{u} i, ackermann_mem_vonNeumann_natCast_iff.2 i.isLt⟩)
    ⟨fun i j h ↦ Fin.ext (ackermann_injective (Subtype.ext_iff.1 h)),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨n, hn, rfl⟩ := mem_vonNeumann_natCast_iff_exists_ackermann.1 hx
        exact ⟨⟨n, hn⟩, rfl⟩⟩

/-- Definitional characterization of `ackermannStageEquiv`. -/
theorem ackermannStageEquiv_def (k : ℕ) :
    ackermannStageEquiv.{u} k =
      Equiv.ofBijective
        (fun i ↦ ⟨ackermann.{u} i, ackermann_mem_vonNeumann_natCast_iff.2 i.isLt⟩)
        ⟨fun i j h ↦ Fin.ext (ackermann_injective (Subtype.ext_iff.1 h)),
          fun ⟨x, hx⟩ ↦ by
            obtain ⟨n, hn, rfl⟩ := mem_vonNeumann_natCast_iff_exists_ackermann.1 hx
            exact ⟨⟨n, hn⟩, rfl⟩⟩ := by
  rfl

/-- Evaluating `ackermannStageEquiv k` at `i : Fin (ackermannTower k)` produces `ackermann i` as a
member of $V_k$. -/
theorem ackermannStageEquiv_apply (k : ℕ) (i : Fin (ackermannTower k)) :
    ackermannStageEquiv.{u} k i =
      ⟨ackermann.{u} i, ackermann_mem_vonNeumann_natCast_iff.2 i.isLt⟩ := by
  rfl

/-- Coercing `ackermannStageEquiv k i` to `ZFSet` yields `ackermann i`. -/
@[simp]
theorem ackermannStageEquiv_apply_coe (k : ℕ) (i : Fin (ackermannTower k)) :
    (ackermannStageEquiv.{u} k i : ZFSet.{u}) = ackermann.{u} i := by
  rfl

/-- Applying `ackermann` to `(ackermannStageEquiv k).symm x` recovers `x`. -/
@[simp]
theorem ackermann_ackermannStageEquiv_symm (k : ℕ) (x : V_ (k : Ordinal.{u})) :
    ackermann.{u} ((ackermannStageEquiv.{u} k).symm x) = x := by
  rw [← ackermannStageEquiv_apply_coe, Equiv.apply_symm_apply]

@[simp]
theorem ackermannStageEquiv_symm_ackermann {k n : ℕ}
    {h : ackermann.{u} n ∈ V_ (k : Ordinal.{u})} :
    (ackermannStageEquiv.{u} k).symm ⟨ackermann.{u} n, h⟩ =
      ⟨n, ackermann_mem_vonNeumann_natCast_iff.1 h⟩ :=
  (ackermannStageEquiv.{u} k).symm_apply_eq.2
    ((ackermannStageEquiv_apply k ⟨n, ackermann_mem_vonNeumann_natCast_iff.1 h⟩).symm)

/-- The finite stage $V_k$ has natural cardinality $t_k$. -/
@[simp]
theorem natCard_vonNeumann_natCast (k : ℕ) :
    Nat.card (V_ (k : Ordinal.{u})) = ackermannTower k := by
  simpa using Nat.card_congr (ackermannStageEquiv.{u} k).symm

/-- Ackermann's canonical bijection $\mathbb{N} \xrightarrow{\sim} V_\omega$. -/
noncomputable def ackermannEquiv : ℕ ≃ V_ (Ordinal.omega0 : Ordinal.{u}) :=
  Equiv.ofBijective
    (fun n ↦ ⟨ackermann.{u} n, ackermann_mem_vonNeumann_omega0 n⟩)
    ⟨fun m n h ↦ ackermann_injective (Subtype.ext_iff.1 h),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨n, rfl⟩ := mem_vonNeumann_omega0_iff_exists_ackermann.1 hx
        exact ⟨n, rfl⟩⟩

/-- Definitional characterization of `ackermannEquiv`. -/
theorem ackermannEquiv_def :
    ackermannEquiv.{u} =
      Equiv.ofBijective
        (fun n ↦ ⟨ackermann.{u} n, ackermann_mem_vonNeumann_omega0 n⟩)
        ⟨fun m n h ↦ ackermann_injective (Subtype.ext_iff.1 h),
          fun ⟨x, hx⟩ ↦ by
            obtain ⟨n, rfl⟩ := mem_vonNeumann_omega0_iff_exists_ackermann.1 hx
            exact ⟨n, rfl⟩⟩ := by
  rfl

/-- Evaluating `ackermannEquiv` at `n : ℕ` produces `ackermann n` as a member of $V_\omega$. -/
theorem ackermannEquiv_apply (n : ℕ) :
    ackermannEquiv.{u} n = ⟨ackermann.{u} n, ackermann_mem_vonNeumann_omega0 n⟩ := by
  rfl

/-- Coercing `ackermannEquiv n` to `ZFSet` yields `ackermann n`. -/
@[simp]
theorem ackermannEquiv_apply_coe (n : ℕ) :
    (ackermannEquiv.{u} n : ZFSet.{u}) = ackermann.{u} n := by
  rfl

/-- Applying `ackermann` to `ackermannEquiv.symm x` recovers `x`. -/
@[simp]
theorem ackermann_ackermannEquiv_symm (x : V_ (Ordinal.omega0 : Ordinal.{u})) :
    ackermann.{u} (ackermannEquiv.{u}.symm x) = x := by
  rw [← ackermannEquiv_apply_coe, Equiv.apply_symm_apply]

@[simp]
theorem ackermannEquiv_symm_ackermann (n : ℕ)
    {h : ackermann.{u} n ∈ V_ (Ordinal.omega0 : Ordinal.{u})} :
    ackermannEquiv.{u}.symm ⟨ackermann.{u} n, h⟩ = n :=
  ackermannEquiv.{u}.symm_apply_eq.2 (ackermannEquiv_apply n).symm

/-- Ackermann's relational isomorphism between $(\mathbb{N}, \mathrm{bit})$ and $(V_\omega, \in)$,
where $\mathrm{bit}(m, n) = 1$ relates $n$ to $m$. -/
noncomputable def ackermannRelIso :
    (fun n m : ℕ ↦ m.testBit n = true) ≃r
      Subrel (· ∈ ·) (· ∈ V_ (Ordinal.omega0 : Ordinal.{u})) where
  toEquiv := ackermannEquiv.{u}
  map_rel_iff' := by simp

/-- Definitional characterization of `ackermannRelIso`. -/
theorem ackermannRelIso_def :
    ackermannRelIso.{u} =
      { toEquiv := ackermannEquiv.{u}
        map_rel_iff' := by simp } := by
  rfl

@[simp]
theorem ackermannRelIso_toEquiv : ackermannRelIso.{u}.toEquiv = ackermannEquiv.{u} := by
  rfl

/-- Evaluating `ackermannRelIso` at `n` agrees with `ackermannEquiv n`. -/
@[simp]
theorem ackermannRelIso_apply (n : ℕ) : ackermannRelIso.{u} n = ackermannEquiv.{u} n := by
  rfl

@[simp]
theorem ackermannRelIso_symm_apply (x : V_ (Ordinal.omega0 : Ordinal.{u})) :
    ackermannRelIso.{u}.symm x = ackermannEquiv.{u}.symm x := by
  rfl

end ZFSet
