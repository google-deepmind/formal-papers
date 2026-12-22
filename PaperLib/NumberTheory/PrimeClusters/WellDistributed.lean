module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

/-!
# Dyadic Progression Counts, Linear-Form Totients, and Maynard's Well-Distribution Hypothesis

This module develops the counting functions over dyadic integer intervals $[x, 2x)$, linear-form
Euler totient ratios $\varphi_L(q) = \varphi(q u) / \varphi(u)$, prime-value counts along affine
linear forms $L_i(n) = u_i n + v_i$, prime-cluster multiplicity counts, and Maynard's well-
distribution predicate (`Int.IsMaynardWellDistributed`) for Bombieri--Vinogradov-type level-of-
distribution hypotheses in arithmetic progressions.

## Main declarations

* `Int.dyadicFinset`, `Int.dyadicCount`, `Int.dyadicModCount`: finite dyadic slice
  $\mathcal{A} \cap [x, 2x)$, its cardinality $\mathcal{A}[x]$, and its residue-class count
  $\mathcal{A}[x; q, a]$, together with exact integer specializations, residue-class partition
  sums, and uniform discrepancy bounds on $\mathbb{Z}$.
* `Nat.linearFormTotient`: the linear-form totient ratio $\varphi_u(q) = \varphi(q u) / \varphi(u)$,
  with exact divisibility $\varphi(u) \mid \varphi(q u)$, positivity, real-quotient casting, super-
  multiplicative lower bound $\varphi(q) \le \varphi_u(q)$, and coprime evaluation.
* `Int.linearFormPrimeCount`, `Int.linearFormPrimeModCount`: prime-hit counts
  $\mathcal{P}_{L, \mathcal{A}}[x]$ and $\mathcal{P}_{L, \mathcal{A}}[x; q, a]$ for an affine
  linear form $L(n) = u n + v$ taking values in a set $P \subseteq \mathbb{N}$.
* `Int.primeClusterValues`, `Int.primeClusterCount`: distinct prime values in
  $\{u_0 n + v_0, \dots, u_{k - 1} n + v_{k - 1}\} \cap P$ at $n \in \mathbb{Z}$ and the dyadic
  cluster count of integers $n \in \mathcal{A} \cap [x, 2x)$ achieving multiplicity at least $m$.
* `Int.IsMaynardWellDistributed`: Maynard's three-part well-distribution predicate for
  $(\mathcal{A}, \mathcal{P}, \mathcal{L}, B, x, \theta)$ with constant $C_H$, together with
  constant monotonicity, subfamily restriction, and unconditional verification of the progression
  conditions (1) and (3) for $\mathcal{A} = \mathbb{Z}$ at $\theta = 1 / 3$
  (`Int.univ_dyadicModCount_wellDistributed`).
* `Int.isMaynardWellDistributed_empty`, `Int.one_le_primeClusterCount_of_sum_pos`,
  `Int.primeClusterCount_zero_one_shifts_eq_zero`, `Int.primeClusterCount_const_form_eq_zero`:
  base cases under standard Lean axioms and sharpness counterexamples showing the necessity of
  both admissibility and distinctness of linear forms in prime-cluster lower bounds.

## References

* Yong-Gao Chen, Yuchen Ding, *Quantitative results of the Romanov type representation
  functions*, arXiv:2204.12287 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-!
## Linear-form Euler totient ratios
-/

namespace Nat

/-- The linear-form Euler totient ratio $\varphi_u(q) = \varphi(q u) / \varphi(u)$ governing the
number of reduced residue classes of $u n + v \pmod{q u}$ liftable from a fixed residue mod $u$. -/
def linearFormTotient (u q : ℕ) : ℕ := (q * u).totient / u.totient

/-- Definitional unfolding of `Nat.linearFormTotient`. -/
theorem linearFormTotient_def (u q : ℕ) :
    Nat.linearFormTotient u q = (q * u).totient / u.totient := rfl

@[simp, grind =]
theorem linearFormTotient_one_left (q : ℕ) : Nat.linearFormTotient 1 q = q.totient := by
  simp [linearFormTotient]

@[simp]
theorem linearFormTotient_one_right {u : ℕ} (hu : 1 ≤ u) : Nat.linearFormTotient u 1 = 1 := by
  rw [linearFormTotient, one_mul]
  exact Nat.div_self (Nat.totient_pos.mpr hu)

/-- For all $u, q \in \mathbb{N}$, $\varphi(u)$ divides $\varphi(q u)$. -/
theorem totient_dvd_totient_mul_left (u q : ℕ) : u.totient ∣ (q * u).totient :=
  Nat.totient_dvd_of_dvd (dvd_mul_left u q)

/-- Exact multiplicative recovery $\varphi_u(q) \varphi(u) = \varphi(q u)$. -/
@[simp, grind =]
theorem linearFormTotient_mul_totient (u q : ℕ) :
    Nat.linearFormTotient u q * u.totient = (q * u).totient :=
  Nat.div_mul_cancel (totient_dvd_totient_mul_left u q)

/-- For $u \ge 1$ and $q \ge 1$, the linear-form totient $\varphi_u(q)$ is at least $1$. -/
theorem one_le_linearFormTotient {u q : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q) :
    1 ≤ Nat.linearFormTotient u q := by
  have hqu_pos : 0 < (q * u).totient := Nat.totient_pos.mpr (Nat.mul_pos hq hu)
  exact Nat.div_pos (Nat.le_of_dvd hqu_pos (totient_dvd_totient_mul_left u q))
    (Nat.totient_pos.mpr hu)

/-- For $u \ge 1$, casting `Nat.linearFormTotient u q` to $\mathbb{R}$ equals the exact real
quotient $\varphi(q u) / \varphi(u)$. -/
theorem cast_linearFormTotient {u : ℕ} (hu : 1 ≤ u) (q : ℕ) :
    (Nat.linearFormTotient u q : ℝ) = ((q * u).totient : ℝ) / (u.totient : ℝ) := by
  rw [linearFormTotient]
  exact Nat.cast_div (totient_dvd_totient_mul_left u q)
    (by exact_mod_cast (Nat.totient_pos.mpr hu).ne')

/-- Super-multiplicativity of $\varphi$ yields $\varphi(q) \le \varphi_u(q)$ whenever $u \ge 1$. -/
theorem totient_le_linearFormTotient {u : ℕ} (hu : 1 ≤ u) (q : ℕ) :
    q.totient ≤ Nat.linearFormTotient u q :=
  (Nat.le_div_iff_mul_le (Nat.totient_pos.mpr hu)).mpr (Nat.totient_super_multiplicative q u)

/-- When $\gcd(q, u) = 1$ and $u \ge 1$, $\varphi_u(q) = \varphi(q)$. -/
theorem linearFormTotient_of_coprime {u q : ℕ} (hu : 1 ≤ u) (hqu : q.Coprime u) :
    Nat.linearFormTotient u q = q.totient := by
  rw [linearFormTotient, Nat.totient_mul hqu, Nat.mul_div_cancel _ (Nat.totient_pos.mpr hu)]

end Nat

/-!
## Dyadic integer slices and progression counts
-/

namespace Int

/-- The finite set of integers $n \in A$ lying in the half-open dyadic interval $[x, 2x)$,
realized as `(Finset.Ico ⌈x⌉ ⌈2 * x⌉).filter (· ∈ A)`. -/
noncomputable def dyadicFinset (A : Set ℤ) (x : ℝ) : Finset ℤ := by
  classical exact (Finset.Ico ⌈x⌉ ⌈2 * x⌉).filter (· ∈ A)

/-- Definitional unfolding of `Int.dyadicFinset`. -/
theorem dyadicFinset_def (A : Set ℤ) (x : ℝ) :
    Int.dyadicFinset A x = (by classical exact (Finset.Ico ⌈x⌉ ⌈2 * x⌉).filter (· ∈ A)) := rfl

@[simp, grind =]
theorem mem_dyadicFinset_iff {A : Set ℤ} {x : ℝ} {n : ℤ} :
    n ∈ Int.dyadicFinset A x ↔ x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ n ∈ A := by
  classical
  rw [dyadicFinset_def, Finset.mem_filter, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, and_assoc]

@[simp, grind =]
theorem dyadicFinset_empty (x : ℝ) : Int.dyadicFinset ∅ x = ∅ := by ext n; simp

@[simp]
theorem dyadicFinset_of_nonpos {A : Set ℤ} {x : ℝ} (hx : x ≤ 0) :
    Int.dyadicFinset A x = ∅ := by
  ext n
  simp only [mem_dyadicFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hxn hn2x _
  linarith

/-- Specialization of `Int.dyadicFinset` to an integer endpoint $x \in \mathbb{Z}$. -/
theorem dyadicFinset_intCast (A : Set ℤ) (x : ℤ) :
    Int.dyadicFinset A (x : ℝ) = (by classical exact (Finset.Ico x (2 * x)).filter (· ∈ A)) := by
  classical
  ext n
  simp only [mem_dyadicFinset_iff, Finset.mem_filter, Finset.mem_Ico, Int.cast_le]
  rw [show (2 : ℝ) * (x : ℝ) = ((2 * x : ℤ) : ℝ) by push_cast; ring, Int.cast_lt, and_assoc]

@[simp, grind =]
theorem dyadicFinset_univ (x : ℝ) : Int.dyadicFinset Set.univ x = Finset.Ico ⌈x⌉ ⌈2 * x⌉ := by
  ext n; simp [Int.ceil_le, Int.lt_ceil]

/-- Specialization of `Int.dyadicFinset Set.univ` to an integer endpoint $x \in \mathbb{Z}$. -/
theorem dyadicFinset_univ_intCast (x : ℤ) :
    Int.dyadicFinset Set.univ (x : ℝ) = Finset.Ico x (2 * x) := by
  rw [dyadicFinset_univ, Int.ceil_intCast,
    show (2 : ℝ) * (x : ℝ) = ((2 * x : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]

/-- Dyadic counting function $\mathcal{A}[x] = \#\{n \in A : x \le n < 2x\}$. -/
noncomputable def dyadicCount (A : Set ℤ) (x : ℝ) : ℕ := (Int.dyadicFinset A x).card

/-- Definitional unfolding of `Int.dyadicCount`. -/
theorem dyadicCount_def (A : Set ℤ) (x : ℝ) :
    Int.dyadicCount A x = (Int.dyadicFinset A x).card := rfl

@[simp, grind =]
theorem dyadicCount_empty (x : ℝ) : Int.dyadicCount ∅ x = 0 := by simp [dyadicCount]

@[simp]
theorem dyadicCount_of_nonpos {A : Set ℤ} {x : ℝ} (hx : x ≤ 0) : Int.dyadicCount A x = 0 := by
  simp [dyadicCount, hx]

@[simp]
theorem dyadicCount_univ_intCast {x : ℤ} (hx : 0 ≤ x) :
    Int.dyadicCount Set.univ (x : ℝ) = x.toNat := by
  lift x to ℕ using hx
  rw [dyadicCount, dyadicFinset_univ_intCast, Int.card_Ico]
  omega

/-- For $x \ge 0$, the full dyadic interval $[x, 2x) \cap \mathbb{Z}$ has cardinality
$\lceil 2x \rceil - \lceil x \rceil$ as a real number. -/
private lemma cast_dyadicCount_univ_eq {x : ℝ} (hx : 0 ≤ x) :
    (Int.dyadicCount Set.univ x : ℝ) = (⌈2 * x⌉ : ℝ) - (⌈x⌉ : ℝ) := by
  have hceil : ⌈x⌉ ≤ ⌈2 * x⌉ := Int.ceil_mono (by linarith)
  rw [dyadicCount, dyadicFinset_univ, Int.card_Ico, ← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr hceil), Int.cast_sub]

/-- Lower bound $x - 1 \le \mathbb{Z}[x]$ for all $x \ge 0$. -/
theorem sub_one_le_dyadicCount_univ {x : ℝ} (hx : 0 ≤ x) :
    x - 1 ≤ (Int.dyadicCount Set.univ x : ℝ) := by
  rw [cast_dyadicCount_univ_eq hx]
  have h1 : 2 * x ≤ (⌈2 * x⌉ : ℝ) := Int.le_ceil (2 * x)
  have h2 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
  linarith

/-- Upper bound $\mathbb{Z}[x] \le x + 1$ for all $x \ge 0$. -/
theorem dyadicCount_univ_le_add_one {x : ℝ} (hx : 0 ≤ x) :
    (Int.dyadicCount Set.univ x : ℝ) ≤ x + 1 := by
  rw [cast_dyadicCount_univ_eq hx]
  have h1 : (⌈2 * x⌉ : ℝ) < 2 * x + 1 := Int.ceil_lt_add_one (2 * x)
  have h2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  linarith

/-- For $x \ge 2$, the dyadic integer count satisfies $x / 2 \le \mathbb{Z}[x]$. -/
theorem div_two_le_dyadicCount_univ {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (Int.dyadicCount Set.univ x : ℝ) := by
  have h := sub_one_le_dyadicCount_univ (by linarith : 0 ≤ x)
  linarith

/-- Dyadic arithmetic-progression counting function
$\mathcal{A}[x; q, a] = \#\{n \in A : x \le n < 2x,\; n \equiv a \pmod q\}$. -/
noncomputable def dyadicModCount (A : Set ℤ) (x : ℝ) (q : ℕ) (a : ℤ) : ℕ :=
  ((Int.dyadicFinset A x).filter (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)])).card

/-- Definitional unfolding of `Int.dyadicModCount`. -/
theorem dyadicModCount_def (A : Set ℤ) (x : ℝ) (q : ℕ) (a : ℤ) :
    Int.dyadicModCount A x q a =
      ((Int.dyadicFinset A x).filter (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)])).card := rfl

@[simp, grind =]
theorem dyadicModCount_empty (x : ℝ) (q : ℕ) (a : ℤ) : Int.dyadicModCount ∅ x q a = 0 := by
  simp [dyadicModCount]

@[simp]
theorem dyadicModCount_of_nonpos {A : Set ℤ} {x : ℝ} (hx : x ≤ 0) (q : ℕ) (a : ℤ) :
    Int.dyadicModCount A x q a = 0 := by simp [dyadicModCount, hx]

@[simp, grind =]
theorem dyadicModCount_one_right (A : Set ℤ) (x : ℝ) (a : ℤ) :
    Int.dyadicModCount A x 1 a = Int.dyadicCount A x := by
  rw [dyadicModCount, dyadicCount, Nat.cast_one, Finset.filter_true_of_mem]
  exact fun _ _ ↦ Int.modEq_one

/-- Congruence invariance of `Int.dyadicModCount` in the residue parameter $a \pmod q$. -/
theorem dyadicModCount_congr {A : Set ℤ} {x : ℝ} {q : ℕ} {a b : ℤ}
    (hab : a ≡ b [ZMOD (q : ℤ)]) :
    Int.dyadicModCount A x q a = Int.dyadicModCount A x q b := by
  rw [dyadicModCount, dyadicModCount]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ ⟨fun h ↦ h.trans hab, fun h ↦ h.trans hab.symm⟩

/-- Every residue-class slice count is bounded by the total dyadic count. -/
theorem dyadicModCount_le_dyadicCount (A : Set ℤ) (x : ℝ) (q : ℕ) (a : ℤ) :
    Int.dyadicModCount A x q a ≤ Int.dyadicCount A x := Finset.card_filter_le _ _

/-- Fiberwise residue-class partition identity for any finite integer set `S` modulo `q ≥ 1`. -/
private lemma sum_range_card_filter_modEq (S : Finset ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (∑ r ∈ Finset.range q, (S.filter (fun n : ℤ ↦ n ≡ (r : ℤ) [ZMOD (q : ℤ)])).card) = S.card := by
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hmaps : ∀ n ∈ S, (n % (q : ℤ)).toNat ∈ Finset.range q := fun n _ ↦ by
    rw [Finset.mem_range]
    have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq0.ne'
    have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hq0
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  congr 1
  refine Finset.filter_congr fun n _ ↦ ?_
  rw [Finset.mem_range] at hr
  have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq0.ne'
  have hr_mod : (r : ℤ) % (q : ℤ) = (r : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr)
  rw [Int.ModEq, hr_mod]
  omega

/-- Partitioning $\mathcal{A}[x]$ across all $q$ residue classes modulo $q \ge 1$ recovers
$\mathcal{A}[x]$. -/
theorem sum_range_dyadicModCount (A : Set ℤ) (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range q, Int.dyadicModCount A x q r = Int.dyadicCount A x :=
  sum_range_card_filter_modEq (Int.dyadicFinset A x) hq

/-- Sharp discrepancy bound $|\mathbb{Z}[x; q, a] - \mathbb{Z}[x] / q| \le 1$ for $x \ge 0$ and
$q \ge 1$. -/
theorem abs_dyadicModCount_univ_sub_div_le_one {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ) :
    |(Int.dyadicModCount Set.univ x q a : ℝ) -
      (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ)| ≤ 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqz_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let L : ℤ := ⌈x⌉
  let R : ℤ := ⌈2 * x⌉
  have hLR : L ≤ R := Int.ceil_mono (by linarith)
  have hLR_r : (L : ℝ) ≤ (R : ℝ) := by exact_mod_cast hLR
  let L' : ℤ := ⌈((L : ℝ) - (a : ℝ)) / (q : ℝ)⌉
  let R' : ℤ := ⌈((R : ℝ) - (a : ℝ)) / (q : ℝ)⌉
  have hLR' : L' ≤ R' := Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hq_pos.le)
  have hbij : ((Finset.Ico L R).filter (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)])) =
      (Finset.Ico L' R').image (fun k : ℤ ↦ a + (q : ℤ) * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hLn, hnR⟩, hmod⟩
      rw [Int.modEq_iff_dvd] at hmod
      obtain ⟨c, hc⟩ := hmod
      have hc_r : (a : ℝ) - (n : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
      refine ⟨-c, ⟨?_, ?_⟩, by linarith⟩
      · rw [Int.ceil_le, div_le_iff₀ hq_pos]
        have hLn_r : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
        push_cast; linarith
      · rw [Int.lt_ceil, lt_div_iff₀ hq_pos]
        have hnR_r : (n : ℝ) < (R : ℝ) := by exact_mod_cast hnR
        push_cast; linarith
    · rintro ⟨k, ⟨hL'k, hkR'⟩, rfl⟩
      rw [Int.ceil_le, div_le_iff₀ hq_pos] at hL'k
      rw [Int.lt_ceil, lt_div_iff₀ hq_pos] at hkR'
      refine ⟨⟨?_, ?_⟩, Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩⟩
      · exact_mod_cast (show (L : ℝ) ≤ ((a + (q : ℤ) * k : ℤ) : ℝ) by push_cast; linarith)
      · exact_mod_cast (show ((a + (q : ℤ) * k : ℤ) : ℝ) < (R : ℝ) by push_cast; linarith)
  have hinj : Function.Injective (fun k : ℤ ↦ a + (q : ℤ) * k) := fun _ _ h ↦
    mul_left_cancel₀ hqz_ne (by linarith)
  have hM : (Int.dyadicModCount Set.univ x q a : ℝ) = (R' : ℝ) - (L' : ℝ) := by
    rw [dyadicModCount, dyadicFinset_univ]
    change (((Finset.Ico L R).filter (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)])).card : ℝ) = _
    rw [hbij, Finset.card_image_of_injective _ hinj, Int.card_Ico, ← Int.cast_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hLR'), Int.cast_sub]
  have hN : (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ) =
      ((R : ℝ) - (a : ℝ)) / (q : ℝ) - ((L : ℝ) - (a : ℝ)) / (q : ℝ) := by
    rw [cast_dyadicCount_univ_eq hx]
    change ((R : ℝ) - (L : ℝ)) / (q : ℝ) = _
    ring
  rw [hM, hN, abs_le]
  have hR1 : ((R : ℝ) - (a : ℝ)) / (q : ℝ) ≤ (R' : ℝ) := Int.le_ceil _
  have hR2 : (R' : ℝ) < ((R : ℝ) - (a : ℝ)) / (q : ℝ) + 1 := Int.ceil_lt_add_one _
  have hL1 : ((L : ℝ) - (a : ℝ)) / (q : ℝ) ≤ (L' : ℝ) := Int.le_ceil _
  have hL2 : (L' : ℝ) < ((L : ℝ) - (a : ℝ)) / (q : ℝ) + 1 := Int.ceil_lt_add_one _
  exact ⟨by linarith, by linarith⟩

/-- Uniform discrepancy bound $|\mathbb{Z}[x; q, a] - \mathbb{Z}[x] / q| \le 2$ for $x \ge 0$ and
$q \ge 1$. -/
theorem abs_dyadicModCount_univ_sub_div_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    |(Int.dyadicModCount Set.univ x q a : ℝ) -
      (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ)| ≤ 2 :=
  le_trans (abs_dyadicModCount_univ_sub_div_le_one hx hq a) (by norm_num)

/-!
## Prime counts along linear forms and prime clusters
-/

/-- Prime-value counting function
$\mathcal{P}_{L, \mathcal{A}}[x] = \#\{n \in A : x \le n < 2x,\; u n + v \in P\}$ for the affine
linear form $L(n) = u n + v$. -/
noncomputable def linearFormPrimeCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ) : ℕ := by
  classical
  exact ((Int.dyadicFinset A x).filter (fun n : ℤ ↦ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))).card

/-- Definitional unfolding of `Int.linearFormPrimeCount`. -/
theorem linearFormPrimeCount_def (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ) :
    Int.linearFormPrimeCount P u v A x = (by
      classical
      exact ((Int.dyadicFinset A x).filter
        (fun n : ℤ ↦ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))).card) := rfl

@[simp, grind =]
theorem linearFormPrimeCount_empty_primes (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ) :
    Int.linearFormPrimeCount ∅ u v A x = 0 := by classical simp [linearFormPrimeCount_def]

@[simp, grind =]
theorem linearFormPrimeCount_empty_set (P : Set ℕ) (u : ℕ) (v : ℤ) (x : ℝ) :
    Int.linearFormPrimeCount P u v ∅ x = 0 := by classical simp [linearFormPrimeCount_def]

@[simp]
theorem linearFormPrimeCount_of_nonpos {P : Set ℕ} {u : ℕ} {v : ℤ} {A : Set ℤ} {x : ℝ}
    (hx : x ≤ 0) : Int.linearFormPrimeCount P u v A x = 0 := by
  classical simp [linearFormPrimeCount_def, hx]

/-- `Int.linearFormPrimeCount` never exceeds `Int.dyadicCount`. -/
theorem linearFormPrimeCount_le_dyadicCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ) :
    Int.linearFormPrimeCount P u v A x ≤ Int.dyadicCount A x := by
  classical
  rw [linearFormPrimeCount_def, dyadicCount_def]
  exact Finset.card_filter_le _ _

/-- Arithmetic-progression prime-value counting function
$\mathcal{P}_{L, \mathcal{A}}[x; q, a] = \#\{n \in A : x \le n < 2x,\; n \equiv a \pmod q,\;
u n + v \in P\}$. -/
noncomputable def linearFormPrimeModCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ)
    (q : ℕ) (a : ℤ) : ℕ := by
  classical
  exact ((Int.dyadicFinset A x).filter
    (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)] ∧ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))).card

/-- Definitional unfolding of `Int.linearFormPrimeModCount`. -/
theorem linearFormPrimeModCount_def (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ)
    (q : ℕ) (a : ℤ) :
    Int.linearFormPrimeModCount P u v A x q a = (by
      classical
      exact ((Int.dyadicFinset A x).filter
        (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)] ∧ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))).card) := rfl

@[simp, grind =]
theorem linearFormPrimeModCount_empty_primes (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ)
    (q : ℕ) (a : ℤ) : Int.linearFormPrimeModCount ∅ u v A x q a = 0 := by
  classical simp [linearFormPrimeModCount_def]

@[simp, grind =]
theorem linearFormPrimeModCount_empty_set (P : Set ℕ) (u : ℕ) (v : ℤ) (x : ℝ) (q : ℕ) (a : ℤ) :
    Int.linearFormPrimeModCount P u v ∅ x q a = 0 := by
  classical simp [linearFormPrimeModCount_def]

@[simp]
theorem linearFormPrimeModCount_of_nonpos {P : Set ℕ} {u : ℕ} {v : ℤ} {A : Set ℤ} {x : ℝ}
    (hx : x ≤ 0) (q : ℕ) (a : ℤ) : Int.linearFormPrimeModCount P u v A x q a = 0 := by
  classical simp [linearFormPrimeModCount_def, hx]

@[simp, grind =]
theorem linearFormPrimeModCount_one_right (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ)
    (a : ℤ) : Int.linearFormPrimeModCount P u v A x 1 a = Int.linearFormPrimeCount P u v A x := by
  classical
  rw [linearFormPrimeModCount_def, linearFormPrimeCount_def]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ by simp [Int.modEq_one]

/-- Congruence invariance of `Int.linearFormPrimeModCount` in $a \pmod q$. -/
theorem linearFormPrimeModCount_congr {P : Set ℕ} {u : ℕ} {v : ℤ} {A : Set ℤ} {x : ℝ}
    {q : ℕ} {a b : ℤ} (hab : a ≡ b [ZMOD (q : ℤ)]) :
    Int.linearFormPrimeModCount P u v A x q a = Int.linearFormPrimeModCount P u v A x q b := by
  classical
  rw [linearFormPrimeModCount_def, linearFormPrimeModCount_def]
  congr 1
  exact Finset.filter_congr fun _ _ ↦
    and_congr_left' ⟨fun h ↦ h.trans hab, fun h ↦ h.trans hab.symm⟩

/-- `Int.linearFormPrimeModCount` is bounded by `Int.linearFormPrimeCount`. -/
theorem linearFormPrimeModCount_le_linearFormPrimeCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ)
    (x : ℝ) (q : ℕ) (a : ℤ) :
    Int.linearFormPrimeModCount P u v A x q a ≤ Int.linearFormPrimeCount P u v A x := by
  classical
  rw [linearFormPrimeModCount_def, linearFormPrimeCount_def]
  exact Finset.card_le_card fun n hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩

/-- `Int.linearFormPrimeModCount` is bounded by `Int.dyadicModCount`. -/
theorem linearFormPrimeModCount_le_dyadicModCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ)
    (x : ℝ) (q : ℕ) (a : ℤ) :
    Int.linearFormPrimeModCount P u v A x q a ≤ Int.dyadicModCount A x q a := by
  classical
  rw [linearFormPrimeModCount_def, dyadicModCount_def]
  exact Finset.card_le_card fun n hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩

/-- Partitioning `Int.linearFormPrimeModCount` across $r \in \{0, \dots, q - 1\}$ for $q \ge 1$
recovers `Int.linearFormPrimeCount`. -/
theorem sum_range_linearFormPrimeModCount (P : Set ℕ) (u : ℕ) (v : ℤ) (A : Set ℤ) (x : ℝ)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range q, Int.linearFormPrimeModCount P u v A x q r =
      Int.linearFormPrimeCount P u v A x := by
  classical
  rw [linearFormPrimeCount_def]
  have h := sum_range_card_filter_modEq
    ((Int.dyadicFinset A x).filter (fun n : ℤ ↦ ∃ p ∈ P, (u : ℤ) * n + v = (p : ℤ))) hq
  rw [← h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [linearFormPrimeModCount_def, Finset.filter_filter]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ and_comm

/-- The finite set of distinct values in $\{u_0 n + v_0, \dots, u_{k - 1} n + v_{k - 1}\}$ that
belong to $P$ (cast to $\mathbb{Z}$). -/
noncomputable def primeClusterValues (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ)
    (n : ℤ) : Finset ℤ := by
  classical
  exact (Finset.univ.image (fun i : Fin k ↦ (u i : ℤ) * n + v i)).filter
    (fun m : ℤ ↦ ∃ p ∈ P, (p : ℤ) = m)

/-- Definitional unfolding of `Int.primeClusterValues`. -/
theorem primeClusterValues_def (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ) (n : ℤ) :
    Int.primeClusterValues P k u v n = (by
      classical
      exact (Finset.univ.image (fun i : Fin k ↦ (u i : ℤ) * n + v i)).filter
        (fun m : ℤ ↦ ∃ p ∈ P, (p : ℤ) = m)) := rfl

@[simp, grind =]
theorem mem_primeClusterValues_iff {P : Set ℕ} {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ}
    {n m : ℤ} :
    m ∈ Int.primeClusterValues P k u v n ↔
      (∃ i : Fin k, (u i : ℤ) * n + v i = m) ∧ ∃ p ∈ P, (p : ℤ) = m := by
  classical simp [primeClusterValues_def]

@[simp, grind =]
theorem primeClusterValues_empty_primes (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ) (n : ℤ) :
    Int.primeClusterValues ∅ k u v n = ∅ := by ext m; simp

@[simp, grind =]
theorem primeClusterValues_zero (P : Set ℕ) (u : Fin 0 → ℕ) (v : Fin 0 → ℤ) (n : ℤ) :
    Int.primeClusterValues P 0 u v n = ∅ := by ext m; simp

/-- The number of distinct prime values in $\{L_0(n), \dots, L_{k - 1}(n)\} \cap P$ is bounded by
the number of indices $i \in \mathrm{Fin}\,k$ with $L_i(n) \in P$. -/
theorem card_primeClusterValues_le_card_filter (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ)
    (v : Fin k → ℤ) (n : ℤ)
    [DecidablePred fun i : Fin k ↦ ∃ p ∈ P, (u i : ℤ) * n + v i = (p : ℤ)] :
    (Int.primeClusterValues P k u v n).card ≤
      (Finset.univ.filter fun i : Fin k ↦ ∃ p ∈ P, (u i : ℤ) * n + v i = (p : ℤ)).card := by
  have hsub : Int.primeClusterValues P k u v n ⊆
      (Finset.univ.filter fun i : Fin k ↦ ∃ p ∈ P, (u i : ℤ) * n + v i = (p : ℤ)).image
        (fun i : Fin k ↦ (u i : ℤ) * n + v i) := fun m hm ↦ by
    rw [mem_primeClusterValues_iff] at hm
    obtain ⟨⟨i, rfl⟩, p, hp, hp_eq⟩ := hm
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, p, hp, hp_eq.symm⟩, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- At most $k$ distinct prime values can occur among $k$ linear forms at $n$. -/
theorem card_primeClusterValues_le (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ) (n : ℤ) :
    (Int.primeClusterValues P k u v n).card ≤ k := by
  classical
  refine le_trans (card_primeClusterValues_le_card_filter P k u v n) ?_
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ ∃ p ∈ P, (u i : ℤ) * n + v i = (p : ℤ)))

/-- Number of integers $n \in A \cap [x, 2x)$ for which at least $m$ distinct values among
$\{u_0 n + v_0, \dots, u_{k - 1} n + v_{k - 1}\}$ belong to $P$. -/
noncomputable def primeClusterCount (A : Set ℤ) (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ)
    (v : Fin k → ℤ) (x m : ℝ) : ℕ :=
  ((Int.dyadicFinset A x).filter
    (fun n : ℤ ↦ m ≤ ((Int.primeClusterValues P k u v n).card : ℝ))).card

/-- Definitional unfolding of `Int.primeClusterCount`. -/
theorem primeClusterCount_def (A : Set ℤ) (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ)
    (x m : ℝ) :
    Int.primeClusterCount A P k u v x m =
      ((Int.dyadicFinset A x).filter
        (fun n : ℤ ↦ m ≤ ((Int.primeClusterValues P k u v n).card : ℝ))).card := rfl

@[simp, grind =]
theorem primeClusterCount_empty_set (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ)
    (x m : ℝ) : Int.primeClusterCount ∅ P k u v x m = 0 := by simp [primeClusterCount]

@[simp]
theorem primeClusterCount_empty_primes (A : Set ℤ) (k : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ)
    (x : ℝ) {m : ℝ} (hm : 0 < m) : Int.primeClusterCount A ∅ k u v x m = 0 := by
  rw [primeClusterCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _
  simp [hm.not_ge]

@[simp]
theorem primeClusterCount_of_nonpos {A : Set ℤ} (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ)
    (v : Fin k → ℤ) {x : ℝ} (hx : x ≤ 0) (m : ℝ) :
    Int.primeClusterCount A P k u v x m = 0 := by simp [primeClusterCount, hx]

/-- `Int.primeClusterCount` never exceeds `Int.dyadicCount`. -/
theorem primeClusterCount_le_dyadicCount (A : Set ℤ) (P : Set ℕ) (k : ℕ) (u : Fin k → ℕ)
    (v : Fin k → ℤ) (x m : ℝ) :
    Int.primeClusterCount A P k u v x m ≤ Int.dyadicCount A x := Finset.card_filter_le _ _

/-- Anti-monotonicity of `Int.primeClusterCount` in the cluster multiplicity threshold $m$. -/
theorem primeClusterCount_anti_threshold {A : Set ℤ} {P : Set ℕ} {k : ℕ} {u : Fin k → ℕ}
    {v : Fin k → ℤ} {x m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    Int.primeClusterCount A P k u v x m₂ ≤ Int.primeClusterCount A P k u v x m₁ :=
  Finset.card_le_card fun n hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, le_trans hm hn.2⟩

/-- Restricting a family of linear forms along an embedding `emb : Fin ℓ ↪ Fin k` cannot increase
the prime-cluster count at any threshold $m$. -/
theorem primeClusterCount_comp_le (A : Set ℤ) (P : Set ℕ) {ℓ k : ℕ} (u : Fin k → ℕ)
    (v : Fin k → ℤ) (emb : Fin ℓ ↪ Fin k) (x m : ℝ) :
    Int.primeClusterCount A P ℓ (u ∘ emb) (v ∘ emb) x m ≤
      Int.primeClusterCount A P k u v x m := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, le_trans hn.2 ?_⟩
  exact_mod_cast Finset.card_le_card fun z hz ↦ by
    rw [mem_primeClusterValues_iff] at hz ⊢
    obtain ⟨⟨j, rfl⟩, hp⟩ := hz
    exact ⟨⟨emb j, rfl⟩, hp⟩

/-!
## Maynard's well-distribution predicate
-/

/-- Maynard's three-part well-distribution predicate for $(\mathcal{A}, \mathcal{P}, \mathcal{L},
B, x, \theta)$ with implied constant $C_H$:
1. $\mathcal{A}$ has Bombieri--Vinogradov mean discrepancy at most
   $C_H \mathcal{A}[x] / (\log x)^{100 k^2}$ up to level $x^\theta$;
2. For each linear form $L_i(n) = u_i n + v_i$, primes in $L_i(\mathcal{A}) \cap P$ have mean
   discrepancy at most $C_H \mathcal{P}_{L_i, \mathcal{A}}[x] / (\log x)^{100 k^2}$ over moduli
   $q \le x^\theta$ coprime to $B$ and residues $a < q$ with $\gcd(L_i(a), q) = 1$;
3. No arithmetic progression of modulus $q < x^\theta$ contains more than
   $C_H \mathcal{A}[x] / q$ elements of $\mathcal{A} \cap [x, 2x)$. -/
def IsMaynardWellDistributed (C_H : ℝ) (A : Set ℤ) (P : Set ℕ) (k : ℕ)
    (u : Fin k → ℕ) (v : Fin k → ℤ) (B : ℕ) (x θ : ℝ) : Prop :=
  (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
      (((Finset.range q).sup fun a : ℕ ↦
        Real.toNNReal |(Int.dyadicModCount A x q a : ℝ) -
          (Int.dyadicCount A x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
    C_H * ((Int.dyadicCount A x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
  (∀ i : Fin k,
    (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) A x q a : ℝ) -
            (Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) /
              (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
      C_H * ((Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) /
        (Real.log x) ^ (100 * k ^ 2))) ∧
  (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ θ → ∀ a : ℤ,
    (Int.dyadicModCount A x q a : ℝ) ≤ C_H * ((Int.dyadicCount A x : ℝ) / (q : ℝ)))

/-- Definitional unfolding of `Int.IsMaynardWellDistributed`. -/
theorem isMaynardWellDistributed_def (C_H : ℝ) (A : Set ℤ) (P : Set ℕ) (k : ℕ)
    (u : Fin k → ℕ) (v : Fin k → ℤ) (B : ℕ) (x θ : ℝ) :
    Int.IsMaynardWellDistributed C_H A P k u v B x θ ↔
      (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
          (((Finset.range q).sup fun a : ℕ ↦
            Real.toNNReal |(Int.dyadicModCount A x q a : ℝ) -
              (Int.dyadicCount A x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
        C_H * ((Int.dyadicCount A x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
      (∀ i : Fin k,
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
            ((((Finset.range q).filter fun a : ℕ ↦
                IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
              Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) A x q a : ℝ) -
                (Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) /
                  (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
          C_H * ((Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) /
            (Real.log x) ^ (100 * k ^ 2))) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ θ → ∀ a : ℤ,
        (Int.dyadicModCount A x q a : ℝ) ≤ C_H * ((Int.dyadicCount A x : ℝ) / (q : ℝ))) :=
  Iff.rfl

@[simp, grind =]
theorem isMaynardWellDistributed_iff {C_H : ℝ} {A : Set ℤ} {P : Set ℕ} {k : ℕ}
    {u : Fin k → ℕ} {v : Fin k → ℤ} {B : ℕ} {x θ : ℝ} :
    Int.IsMaynardWellDistributed C_H A P k u v B x θ ↔
      (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
          (((Finset.range q).sup fun a : ℕ ↦
            Real.toNNReal |(Int.dyadicModCount A x q a : ℝ) -
              (Int.dyadicCount A x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
        C_H * ((Int.dyadicCount A x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
      (∀ i : Fin k,
        (∑ q ∈ (Finset.Icc 1 ⌊x ^ θ⌋₊).filter (fun q ↦ q.Coprime B),
            ((((Finset.range q).filter fun a : ℕ ↦
                IsCoprime ((u i : ℤ) * (a : ℤ) + v i) (q : ℤ)).sup fun a : ℕ ↦
              Real.toNNReal |(Int.linearFormPrimeModCount P (u i) (v i) A x q a : ℝ) -
                (Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) /
                  (Nat.linearFormTotient (u i) q : ℝ)| : NNReal) : ℝ)) ≤
          C_H * ((Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) /
            (Real.log x) ^ (100 * k ^ 2))) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ θ → ∀ a : ℤ,
        (Int.dyadicModCount A x q a : ℝ) ≤ C_H * ((Int.dyadicCount A x : ℝ) / (q : ℝ))) :=
  Iff.rfl

/-- Monotonicity of `Int.IsMaynardWellDistributed` in the constant $C_H$ for $x > 1$. -/
theorem IsMaynardWellDistributed.mono_const {C_H C_H' : ℝ} {A : Set ℤ} {P : Set ℕ} {k : ℕ}
    {u : Fin k → ℕ} {v : Fin k → ℤ} {B : ℕ} {x θ : ℝ}
    (h : Int.IsMaynardWellDistributed C_H A P k u v B x θ) (hx : 1 < x) (hC : C_H ≤ C_H') :
    Int.IsMaynardWellDistributed C_H' A P k u v B x θ := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨le_trans h1 (mul_le_mul_of_nonneg_right hC
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlog.le _))),
    fun i ↦ le_trans (h2 i) (mul_le_mul_of_nonneg_right hC
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlog.le _))),
    fun q hq1 hqx a ↦ le_trans (h3 q hq1 hqx a) (mul_le_mul_of_nonneg_right hC
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))⟩

/-- Passing to any subfamily of size $\ell \le k$ via `emb : Fin ℓ → Fin k` preserves
`Int.IsMaynardWellDistributed` whenever $x \ge e$. -/
theorem IsMaynardWellDistributed.subfamily {C_H : ℝ} {A : Set ℤ} {P : Set ℕ} {k ℓ : ℕ}
    {u : Fin k → ℕ} {v : Fin k → ℤ} {B : ℕ} {x θ : ℝ}
    (h : Int.IsMaynardWellDistributed C_H A P k u v B x θ)
    (hx : Real.exp 1 ≤ x) (emb : Fin ℓ → Fin k) (hℓk : ℓ ≤ k) :
    Int.IsMaynardWellDistributed C_H A P ℓ (u ∘ emb) (v ∘ emb) B x θ := by
  have hlog1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hexp_le : 100 * ℓ ^ 2 ≤ 100 * k ^ 2 :=
    Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hℓk 2)
  have hpow_pos_ℓ : 0 < (Real.log x) ^ (100 * ℓ ^ 2) := by positivity
  have hpow_pos_k : 0 < (Real.log x) ^ (100 * k ^ 2) := by positivity
  have hratio : 1 ≤ (Real.log x) ^ (100 * k ^ 2) / (Real.log x) ^ (100 * ℓ ^ 2) :=
    (one_le_div hpow_pos_ℓ).mpr (pow_le_pow_right₀ hlog1 hexp_le)
  have hscale : ∀ {S N : ℝ}, 0 ≤ S →
      S ≤ C_H * (N / (Real.log x) ^ (100 * k ^ 2)) →
      S ≤ C_H * (N / (Real.log x) ^ (100 * ℓ ^ 2)) := fun hS0 hSN ↦ by
    refine le_trans hSN ?_
    calc
      C_H * (_ / (Real.log x) ^ (100 * k ^ 2))
        ≤ C_H * (_ / (Real.log x) ^ (100 * k ^ 2)) *
            ((Real.log x) ^ (100 * k ^ 2) / (Real.log x) ^ (100 * ℓ ^ 2)) :=
          le_mul_of_one_le_right (le_trans hS0 hSN) hratio
      _ = C_H * (_ / (Real.log x) ^ (100 * ℓ ^ 2)) := by
          have hk_ne : (Real.log x) ^ (100 * k ^ 2) ≠ 0 := hpow_pos_k.ne'
          field_simp [hk_ne]
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hscale (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) h1,
    fun j ↦ hscale (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (h2 (emb j)), h3⟩

/-- Quantitative verification of conditions (1) and (3) of `Int.IsMaynardWellDistributed` for
$A = \mathbb{Z}$ and $\theta = 1 / 3$ with constant $C_H = 2$ whenever $x \ge 8$ and
$(\log x)^{100 k^2} \le x^{2 / 3}$. -/
theorem univ_dyadicModCount_bounds {x : ℝ} (hx : 8 ≤ x) {k : ℕ}
    (hk : (Real.log x) ^ (100 * k ^ 2) ≤ x ^ (2 / 3 : ℝ)) :
    (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊,
        (((Finset.range q).sup fun a : ℕ ↦
          Real.toNNReal |(Int.dyadicModCount Set.univ x q a : ℝ) -
            (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
      2 * ((Int.dyadicCount Set.univ x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
    (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ (1 / 3 : ℝ) → ∀ a : ℤ,
      (Int.dyadicModCount Set.univ x q a : ℝ) ≤
        2 * ((Int.dyadicCount Set.univ x : ℝ) / (q : ℝ))) := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < (Real.log x) ^ (100 * k ^ 2) :=
    pow_pos (Real.log_pos (by linarith : 1 < x)) _
  have hN_half : x / 2 ≤ (Int.dyadicCount Set.univ x : ℝ) :=
    div_two_le_dyadicCount_univ (by linarith)
  have hx_split : x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) = x := by
    rw [← Real.rpow_add hx_pos]; norm_num
  constructor
  · have hsum_le : (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊,
        (((Finset.range q).sup fun a : ℕ ↦
          Real.toNNReal |(Int.dyadicModCount Set.univ x q a : ℝ) -
            (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
        (⌊x ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
      refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun q hq ↦ ?_) (by simp)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hsup : ((Finset.range q).sup fun a : ℕ ↦
          Real.toNNReal |(Int.dyadicModCount Set.univ x q a : ℝ) -
            (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ)|) ≤ (1 : NNReal) :=
        Finset.sup_le fun a _ ↦
          Real.toNNReal_le_one.mpr (abs_dyadicModCount_univ_sub_div_le_one hx0 hq1 (a : ℤ))
      simpa only [NNReal.coe_one] using NNReal.coe_le_coe.mpr hsup
    refine le_trans (le_trans hsum_le (Nat.floor_le (Real.rpow_nonneg hx0 _))) ?_
    rw [← mul_div_assoc, le_div_iff₀ hpow_pos]
    calc
      x ^ (1 / 3 : ℝ) * (Real.log x) ^ (100 * k ^ 2)
        ≤ x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hx0 _)
      _ = x := hx_split
      _ ≤ 2 * (Int.dyadicCount Set.univ x : ℝ) := by linarith
  · intro q hq1 hqx a
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hcube : x ^ (1 / 3 : ℝ) ≤ x / 2 := by
      have h1 : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
      have hx2 : 8 ≤ x * x := by nlinarith
      have h2 : x ≤ (x / 2) ^ (3 : ℕ) := by ring_nf; nlinarith
      exact le_of_pow_le_pow_left₀ (by omega : 3 ≠ 0) (by linarith) (by linarith)
    have hone_le : 1 ≤ (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ) :=
      (one_le_div hq_pos).mpr (by linarith)
    have habs := (abs_le.mp (abs_dyadicModCount_univ_sub_div_le_one hx0 hq1 a)).2
    linarith

/-- Unconditional verification of conditions (1) and (3) of `Int.IsMaynardWellDistributed` for
$\mathcal{A} = \mathbb{Z}$ and $\theta = 1 / 3$: for every $\alpha < 1 / 2$, there exists
$x_0 \ge 8$ such that for all $x \ge x_0$ and all $k \le (\log x)^\alpha$, both progression
conditions hold with constant $C_H = 2$. -/
theorem univ_dyadicModCount_wellDistributed {α : ℝ} (hα : α < 1 / 2) :
    ∃ x₀ : ℝ, 8 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, (k : ℝ) ≤ (Real.log x) ^ α →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊,
          (((Finset.range q).sup fun a : ℕ ↦
            Real.toNNReal |(Int.dyadicModCount Set.univ x q a : ℝ) -
              (Int.dyadicCount Set.univ x : ℝ) / (q : ℝ)| : NNReal) : ℝ)) ≤
        2 * ((Int.dyadicCount Set.univ x : ℝ) / (Real.log x) ^ (100 * k ^ 2)) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) < x ^ (1 / 3 : ℝ) → ∀ a : ℤ,
        (Int.dyadicModCount Set.univ x q a : ℝ) ≤
          2 * ((Int.dyadicCount Set.univ x : ℝ) / (q : ℝ))) := by
  let β : ℝ := max α 0
  have hβ_lt : β < 1 / 2 := max_lt hα (by norm_num)
  let δ : ℝ := (1 - 2 * β) / 2
  have hδ : 0 < δ := by change 0 < (1 - 2 * β) / 2; linarith
  let x₀ : ℝ := max 8 (Real.exp (max 1 ((150 / δ) ^ (1 / δ))))
  refine ⟨x₀, le_max_left _ _, fun x hx k hk ↦ ?_⟩
  have hx8 : 8 ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp (max 1 ((150 / δ) ^ (1 / δ))) ≤ x := le_trans (le_max_right _ _) hx
  have hL_ge : max 1 ((150 / δ) ^ (1 / δ)) ≤ Real.log x := by
    rw [← Real.log_exp (max 1 ((150 / δ) ^ (1 / δ)))]
    exact Real.log_le_log (Real.exp_pos _) hx_exp
  set L : ℝ := Real.log x
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL_thresh : (150 / δ) ^ (1 / δ) ≤ L := le_trans (le_max_right _ _) hL_ge
  have h150_pos : 0 ≤ 150 / δ := by positivity
  have hLδ_ge : 150 / δ ≤ L ^ δ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg h150_pos _) hL_thresh hδ.le
    rwa [← Real.rpow_mul h150_pos, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hk_β : (k : ℝ) ≤ L ^ β :=
    le_trans hk (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left α 0))
  have hk_sq : (k : ℝ) ^ (2 : ℕ) ≤ L ^ (2 * β) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_β 2
    rwa [← Real.rpow_natCast (L ^ β) 2, ← Real.rpow_mul hL_pos.le, mul_comm β] at h
  have hlogL : Real.log L ≤ L ^ δ / δ := by
    have h1 : Real.log (L ^ δ) ≤ L ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos δ)
    rw [Real.log_rpow hL_pos δ] at h1
    rw [le_div_iff₀ hδ]
    linarith
  have hlog_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlog_bound : Real.log (L ^ (100 * k ^ 2)) ≤ Real.log (x ^ (2 / 3 : ℝ)) := by
    rw [Real.log_pow, Real.log_rpow (by linarith : 0 < x)]
    push_cast
    calc
      100 * (k : ℝ) ^ 2 * Real.log L
        ≤ 100 * L ^ (2 * β) * (L ^ δ / δ) := by
          refine mul_le_mul ?_ hlogL hlog_nonneg (by positivity)
          exact mul_le_mul_of_nonneg_left hk_sq (by norm_num)
      _ = (100 / δ) * (L ^ (2 * β) * L ^ δ) := by ring
      _ ≤ (2 / 3 * L ^ δ) * (L ^ (2 * β) * L ^ δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h100 : 100 / δ = (2 / 3 : ℝ) * (150 / δ) := by ring
          linarith
      _ = 2 / 3 * (L ^ (2 * β) * (L ^ δ * L ^ δ)) := by ring
      _ = 2 / 3 * L := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          have hexp : 2 * β + (δ + δ) = 1 := by
            change 2 * β + ((1 - 2 * β) / 2 + (1 - 2 * β) / 2) = 1; ring
          rw [hexp, Real.rpow_one]
  have hk_pow : L ^ (100 * k ^ 2) ≤ x ^ (2 / 3 : ℝ) := by
    rw [← Real.exp_log (pow_pos hL_pos (100 * k ^ 2)),
      ← Real.exp_log (Real.rpow_pos_of_pos (by linarith : 0 < x) (2 / 3 : ℝ))]
    exact Real.exp_le_exp.mpr hlog_bound
  exact univ_dyadicModCount_bounds hx8 hk_pow

/-!
## Base cases and hypothesis-sharpness counterexamples
-/

/-- Base case: the empty set $\mathcal{A} = \emptyset$ vacuously satisfies
`Int.IsMaynardWellDistributed` for all parameters. -/
@[simp high]
theorem isMaynardWellDistributed_empty (C_H : ℝ) (P : Set ℕ) (k : ℕ)
    (u : Fin k → ℕ) (v : Fin k → ℤ) (B : ℕ) (x θ : ℝ) :
    Int.IsMaynardWellDistributed C_H ∅ P k u v B x θ := by
  rw [isMaynardWellDistributed_iff]
  refine ⟨?_, ?_, fun _ _ _ _ ↦ by simp⟩
  · refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (0 : ℝ)) fun q _ ↦ ?_) (by simp)
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ (by simp : Real.toNNReal _ ≤ 0))
  · intro i
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (0 : ℝ)) fun q _ ↦ ?_) (by simp)
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ (by simp : Real.toNNReal _ ≤ 0))

/-- Base case at threshold $m \le 1$: whenever the sum of prime counts across $L_0, \dots, L_{k-1}$
is positive, at least one integer $n \in A \cap [x, 2x)$ produces at least one prime value in
$\{L_0(n), \dots, L_{k-1}(n)\} \cap P$, so `Int.primeClusterCount A P k u v x m ≥ 1`. -/
theorem one_le_primeClusterCount_of_sum_pos {A : Set ℤ} {P : Set ℕ} {k : ℕ}
    {u : Fin k → ℕ} {v : Fin k → ℤ} {x m : ℝ} (hm : m ≤ 1)
    (hsum : 0 < ∑ i : Fin k, Int.linearFormPrimeCount P (u i) (v i) A x) :
    1 ≤ Int.primeClusterCount A P k u v x m := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
  have hi_pos : 0 < Int.linearFormPrimeCount P (u i) (v i) A x := Nat.pos_of_ne_zero hi
  rw [linearFormPrimeCount_def, Finset.card_pos] at hi_pos
  obtain ⟨n, hn⟩ := hi_pos
  rw [Finset.mem_filter] at hn
  obtain ⟨hnA, p, hpP, hp_eq⟩ := hn
  have hmem : (p : ℤ) ∈ Int.primeClusterValues P k u v n :=
    mem_primeClusterValues_iff.mpr ⟨⟨i, hp_eq⟩, p, hpP, rfl⟩
  have hcard1 : 1 ≤ (Int.primeClusterValues P k u v n).card := Finset.card_pos.mpr ⟨(p : ℤ), hmem⟩
  have hm_le : m ≤ ((Int.primeClusterValues P k u v n).card : ℝ) :=
    le_trans hm (by exact_mod_cast hcard1)
  exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hnA, hm_le⟩⟩

/-- Sharpness of admissibility: for the non-admissible consecutive shifts $L_0(n) = n$ and
$L_1(n) = n + 1$ (`u = ![1, 1]`, `v = ![0, 1]`), no $n \ge 3$ can make both $n$ and $n + 1$ prime,
so the prime-cluster count at multiplicity $m = 2$ vanishes identically for all $x \ge 3$. -/
theorem primeClusterCount_zero_one_shifts_eq_zero (A : Set ℤ) {x : ℝ} (hx : 3 ≤ x) :
    Int.primeClusterCount A {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] x 2 = 0 := by
  rw [primeClusterCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hcard
  rw [mem_dyadicFinset_iff] at hn
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast (le_trans hx hn.1 : (3 : ℝ) ≤ (n : ℝ))
  lift n to ℕ using (by omega : 0 ≤ n)
  have hcard_nat : 2 ≤ (Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] (n : ℤ)).card :=
    by exact_mod_cast hcard
  have hsub : Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] (n : ℤ) ⊆
      {(n : ℤ), (n : ℤ) + 1} := fun z hz ↦ by
    rw [mem_primeClusterValues_iff] at hz
    obtain ⟨⟨i, rfl⟩, _⟩ := hz
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  have hboth : Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] (n : ℤ) =
      {(n : ℤ), (n : ℤ) + 1} := Finset.eq_of_subset_of_card_le hsub
    (le_trans ((Finset.card_insert_le _ _).trans (by simp)) hcard_nat)
  have hn_mem : (n : ℤ) ∈ Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] (n : ℤ) := by
    rw [hboth]; simp
  have hn1_mem :
      (n : ℤ) + 1 ∈ Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] (n : ℤ) := by
    rw [hboth]; simp
  obtain ⟨_, p₀, hp₀, hp₀_eq⟩ := mem_primeClusterValues_iff.mp hn_mem
  obtain ⟨_, p₁, hp₁, hp₁_eq⟩ := mem_primeClusterValues_iff.mp hn1_mem
  have hp₀_n : p₀ = n := by exact_mod_cast hp₀_eq
  have hp₁_n : p₁ = n + 1 := by omega
  rw [Set.mem_ofPred_eq, hp₀_n] at hp₀
  rw [Set.mem_ofPred_eq, hp₁_n] at hp₁
  rcases hp₀.eq_two_or_odd with rfl | hodd₀
  · omega
  · rcases hp₁.eq_two_or_odd with h2 | hodd₁ <;> omega

/-- Sharpness of the bound $x \ge 3$ in `Int.primeClusterCount_zero_one_shifts_eq_zero`: at
$x = 2$, $n = 2 \in [2, 4)$ yields the prime pair $\{2, 3\}$, so the multiplicity-$2$ cluster count
equals $1$. -/
theorem primeClusterCount_zero_one_shifts_two :
    Int.primeClusterCount Set.univ {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] 2 2 = 1 := by
  have hdyad : Int.dyadicFinset Set.univ (2 : ℝ) = {2, 3} := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, dyadicFinset_univ_intCast]
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  have hval2 : (Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] 2).card = 2 := by
    have hset : Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] 2 = {2, 3} := by
      ext z
      rw [mem_primeClusterValues_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, rfl⟩, _⟩
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by norm_num⟩, 2, Nat.prime_two, rfl⟩
        · exact ⟨⟨1, by norm_num⟩, 3, Nat.prime_three, rfl⟩
    rw [hset, Finset.card_pair (by norm_num)]
  have hval3 : (Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] 3).card ≤ 1 := by
    have h4 : (4 : ℤ) ∉ Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] 3 := by
      rw [mem_primeClusterValues_iff]
      rintro ⟨_, p, hp, hp_eq⟩
      have hp4 : p = 4 := by exact_mod_cast hp_eq
      rw [Set.mem_ofPred_eq, hp4] at hp
      exact absurd hp (by decide)
    have hsub : Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] 3 ⊆ {3} := fun z hz ↦ by
      obtain ⟨⟨i, hzi⟩, _⟩ := mem_primeClusterValues_iff.mp hz
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · have hz3 : z = 3 := by norm_num at hzi; omega
        simp [hz3]
      · have hz4 : z = 4 := by norm_num at hzi; omega
        exact False.elim (h4 (hz4 ▸ hz))
    exact le_trans (Finset.card_le_card hsub) (by simp)
  rw [primeClusterCount, hdyad]
  let Pval := Int.primeClusterValues {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1]
  have hfilt : ({2, 3} : Finset ℤ).filter (fun n : ℤ ↦ (2 : ℝ) ≤ ((Pval n).card : ℝ)) = {2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hn⟩
      · rfl
      · have hle : ((Pval 3).card : ℝ) ≤ 1 := by exact_mod_cast hval3
        linarith
    · rintro rfl
      exact ⟨Or.inl rfl, by rw [show Pval 2 = _ from rfl, hval2]; norm_num⟩
  rw [hfilt, Finset.card_singleton]

/-- Sharpness of distinctness of linear forms: for a constant family $L_i(n) = u_0 n + v_0$
($0 \le i < k$), at most one distinct value can arise at each $n$, so the prime-cluster count
vanishes identically whenever $m > 1$. -/
theorem primeClusterCount_const_form_eq_zero (A : Set ℤ) (P : Set ℕ) (k : ℕ)
    (u₀ : ℕ) (v₀ : ℤ) (x : ℝ) {m : ℝ} (hm : 1 < m) :
    Int.primeClusterCount A P k (fun _ ↦ u₀) (fun _ ↦ v₀) x m = 0 := by
  rw [primeClusterCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ hn
  have hsub : Int.primeClusterValues P k (fun _ ↦ u₀) (fun _ ↦ v₀) n ⊆
      {(u₀ : ℤ) * n + v₀} := fun z hz ↦ by
    rw [mem_primeClusterValues_iff] at hz
    obtain ⟨⟨_, rfl⟩, _⟩ := hz
    exact Finset.mem_singleton_self _
  have hle : (Int.primeClusterValues P k (fun _ ↦ u₀) (fun _ ↦ v₀) n).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hle_r : ((Int.primeClusterValues P k (fun _ ↦ u₀) (fun _ ↦ v₀) n).card : ℝ) ≤ 1 :=
    by exact_mod_cast hle
  linarith

end Int
