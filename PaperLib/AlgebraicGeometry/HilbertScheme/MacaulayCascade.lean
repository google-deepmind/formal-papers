/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Macaulay Cascades, Kruskal--Katona Shadows, and Gotzmann Polynomials

This module develops the combinatorial foundation for Macaulay's Hilbert function bound and
Gotzmann's persistence theorem on projective space:

1. **Macaulay $d$-cascades, binomial expansions, upper growth, and lower shadow**:
   unique colexicographic $d$-binomial expansion $c = \sum_{i = 1}^d \binom{a_i}{i}$, the order
   isomorphism from Macaulay $d$-cascades onto $\mathbb{N}$, the Macaulay upper growth operator
   $c^{\langle d \rangle}$, the Kruskal--Katona lower shadow operator $\partial_d(c)$, their
   monotonicity, and top-term Pascal decompositions.
2. **Numerical Kruskal--Katona shadow theorem**:
   sharp lower bound $|\partial \mathcal{A}| \ge \partial_d(|\mathcal{A}|)$ for $d$-uniform set
   families on $\mathrm{Fin}\,N$, attained on colexicographic initial segments.
3. **Gotzmann's binomial persistence formula and Hilbert polynomial**:
   the Gotzmann polynomial $G_b(t) = \sum_{j = 1}^r \binom{t + b_j - j}{b_j - 1}$, exact Macaulay
   growth persistence $G_b(m)^{\langle m \rangle} = G_b(m + 1)$ for $m \ge r$, and the converse
   Gotzmann parameterization attached to any $(d, c)$.

## Main declarations

* `Nat.MacaulayCascade`, `Nat.macaulayBinomVal`, `Nat.macaulayCascade`,
  `Nat.existsUnique_macaulayCascade`, `Nat.macaulayCascadeOrderIso`, `Nat.macaulayUpper`,
  `Nat.macaulayShadow`, `Nat.macaulayUpper_choose`, `Nat.macaulayUpper_mono`,
  `Nat.macaulayShadow_mono`, `Nat.macaulayUpper_choose_add`, `Nat.macaulayShadow_choose_add`
* `Finset.macaulayShadow_card_le_card_shadow`,
  `Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow`
* `Nat.gotzmannEval`, `Polynomial.gotzmannPoly`, `Polynomial.eval_gotzmannPoly_natCast`,
  `Nat.macaulayUpper_gotzmannEval`, `Nat.gotzmannParamLen`, `Nat.gotzmannParam`,
  `Nat.gotzmannEval_gotzmannParam_self`, `Nat.gotzmannEval_gotzmannParam_succ`,
  `Nat.macaulayUpper_gotzmannEval_gotzmannParam`
-/

@[expose] public section

namespace Nat

/-! ### 1. Macaulay cascades, binomial expansions, upper growth, and shadows -/

/-- A **Macaulay `d`-cascade** is a strictly increasing tuple of `d` natural numbers equipped with
the colexicographic linear order (`Colex (Fin d → ℕ)`), comparing the top index first. -/
abbrev MacaulayCascade (d : ℕ) : Type := {a : Colex (Fin d → ℕ) // StrictMono (ofColex a)}

/-- The `d`-binomial value $\sum_{i = 0}^{d - 1} \binom{a_i}{i + 1}$ of a tuple `a : Fin d → ℕ`. -/
def macaulayBinomVal (d : ℕ) (a : Fin d → ℕ) : ℕ := ∑ i : Fin d, (a i).choose (i.val + 1)

/-- Definitional expansion of `Nat.macaulayBinomVal`. -/
theorem macaulayBinomVal_def (d : ℕ) (a : Fin d → ℕ) :
    macaulayBinomVal d a = ∑ i : Fin d, (a i).choose (i.val + 1) := rfl

/-- The `0`-binomial value of any empty tuple is `0`. -/
@[simp, grind =] theorem macaulayBinomVal_zero (a : Fin 0 → ℕ) : macaulayBinomVal 0 a = 0 := by
  simp [macaulayBinomVal]

/-- The `d`-binomial value of the minimal cascade `i ↦ i.val` is `0`. -/
@[simp, grind =] theorem macaulayBinomVal_id (d : ℕ) : macaulayBinomVal d (fun i ↦ i.val) = 0 := by
  simp [macaulayBinomVal]

/-- Appending `m` to a `d`-tuple adds `m.choose (d + 1)` to its binomial value. -/
theorem macaulayBinomVal_snoc {d : ℕ} (a : Fin d → ℕ) (m : ℕ) :
    macaulayBinomVal (d + 1) (Fin.snoc (α := fun _ ↦ ℕ) a m) =
      macaulayBinomVal d a + m.choose (d + 1) := by
  rw [macaulayBinomVal, Fin.sum_univ_castSucc]; simp [macaulayBinomVal, add_comm]

private lemma strictMono_le_sub {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a)
    {i r : Fin d} (hir : i ≤ r) : a i + (r.val - i.val) ≤ a r := by
  induction h : r.val - i.val generalizing i with
  | zero => have heq : i = r := by ext; omega
            simp [heq]
  | succ k ih =>
    let i' : Fin d := ⟨i.val + 1, by omega⟩
    have hi' : a i + 1 ≤ a i' := ha (show i < i' by simp [Fin.lt_def, i'])
    have := ih (show i' ≤ r by simp [Fin.le_def, i']; omega) (by simp [i']; omega)
    omega

private lemma strictMono_ge_index {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a) (i : Fin d) :
    i.val ≤ a i := by
  let z : Fin d := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have h := strictMono_le_sub ha (show z ≤ i by simp [Fin.le_def, z])
  simp only [z] at h; omega

private lemma sum_choose_lt_succ (r m : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (m + i).choose (i + 1) < (m + r + 1).choose (r + 1) := by
  induction r with
  | zero => simp [Nat.choose_one_right]
  | succ r ih =>
    rw [Finset.sum_range_succ, show m + (r + 1) + 1 = (m + r + 1) + 1 by omega,
      Nat.choose_succ_succ]
    exact Nat.add_lt_add_right ih _

private lemma sum_choose_shift_lt_succ (r m : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (m + i + 1).choose (i + 2) < (m + r + 2).choose (r + 2) := by
  induction r with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    change (m + 1).choose 2 < (m + 1).choose 1 + (m + 1).choose 2
    rw [Nat.choose_one_right]; omega
  | succ r ih =>
    rw [Finset.sum_range_succ, show m + (r + 1) + 2 = (m + r + 2) + 1 by omega,
      Nat.choose_succ_succ]
    exact Nat.add_lt_add_right ih _

private lemma sum_Iic_eq_range {d : ℕ} (r : Fin d) (f : ℕ → ℕ) :
    ∑ i ∈ ({i : Fin d | i ≤ r} : Finset (Fin d)), f i.val = ∑ k ∈ Finset.range (r.val + 1), f k :=
  Finset.sum_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
                   rw [Finset.mem_range]; omega)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (show k ≤ r.val by rw [Finset.mem_range] at hk; omega)⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- On strictly increasing tuples, `macaulayBinomVal d` is strictly monotone with respect to the
colexicographic order (`toColex a < toColex b`). -/
theorem macaulayBinomVal_lt_of_toColex_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictMono a) (hab : toColex a < toColex b) :
    macaulayBinomVal d a < macaulayBinomVal d b := by
  rcases hab with ⟨r, hgt, hlt⟩
  change a r < b r at hlt
  let S_le : Finset (Fin d) := {i | i ≤ r}
  let S_gt : Finset (Fin d) := {i | r < i}
  have hunion : S_le ∪ S_gt = Finset.univ := by ext i; simp [S_le, S_gt, le_or_gt]
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp [S_le, S_gt] at h1 h2; omega
  rw [macaulayBinomVal, ← hunion, Finset.sum_union hdisj,
    macaulayBinomVal, ← hunion, Finset.sum_union hdisj]
  have htail : ∑ i ∈ S_gt, (a i).choose (i.val + 1) = ∑ i ∈ S_gt, (b i).choose (i.val + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : a i = b i := hgt i (by simpa [S_gt] using hi)
      rw [hij]
  rw [htail, add_lt_add_iff_right]
  have hr_ge : r.val ≤ a r := strictMono_ge_index ha r
  have hle_sum : ∑ i ∈ S_le, (a i).choose (i.val + 1) ≤
      ∑ k ∈ Finset.range (r.val + 1), (a r - r.val + k).choose (k + 1) := by
    rw [← sum_Iic_eq_range r (fun k ↦ (a r - r.val + k).choose (k + 1))]
    refine Finset.sum_le_sum fun i hi ↦ Nat.choose_le_choose _ ?_
    have hsub : a i + (r.val - i.val) ≤ a r := strictMono_le_sub ha (by simpa [S_le] using hi)
    omega
  have hlt1 : ∑ k ∈ Finset.range (r.val + 1), (a r - r.val + k).choose (k + 1) <
      (a r + 1).choose (r.val + 1) := by
    simpa [Nat.sub_add_cancel hr_ge] using sum_choose_lt_succ r.val (a r - r.val)
  have hle3 : (b r).choose (r.val + 1) ≤ ∑ i ∈ S_le, (b i).choose (i.val + 1) :=
    Finset.single_le_sum (f := fun i : Fin d ↦ (b i).choose (i.val + 1)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  exact (hle_sum.trans_lt hlt1).trans_le ((Nat.choose_le_choose _ hlt).trans hle3)

/-- `macaulayBinomVal d` is strictly monotone on `MacaulayCascade d`. -/
theorem macaulayBinomVal_strictMono (d : ℕ) :
    StrictMono (fun x : MacaulayCascade d ↦ macaulayBinomVal d (ofColex x.val)) := fun x _ h ↦
  macaulayBinomVal_lt_of_toColex_lt x.property h

/-- Two strictly increasing `d`-tuples with equal `macaulayBinomVal` are identical. -/
theorem eq_of_strictMono_of_macaulayBinomVal_eq {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (h : macaulayBinomVal d a = macaulayBinomVal d b) :
    a = b := by
  have heq : (⟨toColex a, ha⟩ : MacaulayCascade d) = ⟨toColex b, hb⟩ :=
    (macaulayBinomVal_strictMono d).injective h
  simpa using congrArg (fun x : MacaulayCascade d ↦ ofColex x.val) heq

/-- Canonical Macaulay `d`-cascade witness attached to `(d, c) : ℕ × ℕ`. For `d = 0` it is the
empty tuple; for `d ≥ 1` it computes the greedy `d`-binomial cascade of `c`. -/
def macaulayCascade : (d : ℕ) → ℕ → Fin d → ℕ
  | 0, _ => Fin.elim0
  | 1, c => fun _ ↦ c
  | d' + 2, c =>
    if c = 0 then fun i ↦ i.val
    else
      let m := Nat.findGreatest (fun m ↦ m.choose (d' + 2) ≤ c) (c + d' + 2)
      Fin.snoc (α := fun _ ↦ ℕ) (macaulayCascade (d' + 1) (c - m.choose (d' + 2))) m

/-- Definitional case-split formula for `Nat.macaulayCascade`. -/
theorem macaulayCascade_def (d c : ℕ) :
    macaulayCascade d c = match d with
      | 0 => Fin.elim0
      | 1 => fun _ ↦ c
      | d' + 2 => if c = 0 then fun i ↦ i.val else
          let m := Nat.findGreatest (fun m ↦ m.choose (d' + 2) ≤ c) (c + d' + 2)
          Fin.snoc (α := fun _ ↦ ℕ) (macaulayCascade (d' + 1) (c - m.choose (d' + 2))) m := by
  cases d with
  | zero => rfl
  | succ d => cases d <;> rfl

/-- The Macaulay `d`-cascade of `0` is the minimal cascade `i ↦ i.val`. -/
@[simp, grind =] theorem macaulayCascade_zero_right (d : ℕ) (i : Fin d) :
    macaulayCascade d 0 i = i.val := by
  rcases d with _ | _ | d'
  · exact i.elim0
  · rw [Fin.eq_zero i]; rfl
  · simp [macaulayCascade]

/-- The `1`-cascade of `c` has sole entry `c`. -/
@[simp, grind =] theorem macaulayCascade_one (c : ℕ) (i : Fin 1) : macaulayCascade 1 c i = c := rfl

private lemma choose_le_self_add (k c : ℕ) : c ≤ (c + k).choose (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show c + (k + 1) = (c + k) + 1 by omega, Nat.choose_succ_succ]; omega

/-- Greedy top-term specification: for `c ≠ 0`, the maximal `m ≤ c + d + 2` with
`m.choose (d + 2) ≤ c` satisfies `d + 2 ≤ m`, `m.choose (d + 2) ≤ c`, and
`c < (m + 1).choose (d + 2)`. -/
protected lemma findGreatest_choose_spec (d : ℕ) {c : ℕ} (hc : c ≠ 0) :
    let m := Nat.findGreatest (fun m ↦ m.choose (d + 2) ≤ c) (c + d + 2)
    d + 2 ≤ m ∧ m.choose (d + 2) ≤ c ∧ c < (m + 1).choose (d + 2) := by
  set m := Nat.findGreatest (fun k ↦ k.choose (d + 2) ≤ c) (c + d + 2)
  have hd_le : (d + 2).choose (d + 2) ≤ c := by simp; omega
  have hm_ge : d + 2 ≤ m := Nat.le_findGreatest (by omega) hd_le
  have hm_le : m.choose (d + 2) ≤ c :=
    Nat.findGreatest_spec (P := fun k ↦ k.choose (d + 2) ≤ c) (by omega) hd_le
  have hm_lt_top : m < c + d + 2 := by
    by_contra! hge
    have heq : m = c + d + 2 := le_antisymm (Nat.findGreatest_le _) hge
    have hle' : (c + d + 2).choose (d + 2) ≤ c := heq ▸ hm_le
    have hbig : c + 1 ≤ ((c + 1) + (d + 1)).choose (d + 2) := choose_le_self_add (d + 1) (c + 1)
    rw [show c + 1 + (d + 1) = c + d + 2 by omega] at hbig; omega
  exact ⟨hm_ge, hm_le, not_le.mp (Nat.findGreatest_is_greatest
    (P := fun k ↦ k.choose (d + 2) ≤ c) (Nat.lt_succ_self m) (by omega))⟩

private lemma snoc_strictMono {d : ℕ} {a : Fin (d + 1) → ℕ} {m : ℕ}
    (ha : StrictMono a) (hm : a (Fin.last d) < m) :
    StrictMono (Fin.snoc (α := fun _ ↦ ℕ) a m) := by
  intro i j
  refine Fin.lastCases (fun hij ↦ False.elim ((Fin.le_last j).not_gt hij)) (fun i' ↦ ?_) i
  refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact (ha.monotone (Fin.le_last i')).trans_lt hm
  · simp only [Fin.snoc_castSucc]
    exact ha (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- `macaulayCascade d c` is strictly increasing for all `d` and `c`, and has binomial value `c`
whenever `1 ≤ d`. -/
theorem strictMono_macaulayCascade_and_val :
    ∀ (d c : ℕ), StrictMono (macaulayCascade d c) ∧
      (1 ≤ d → macaulayBinomVal d (macaulayCascade d c) = c)
  | 0, _ => ⟨fun i ↦ i.elim0, fun h ↦ by omega⟩
  | 1, _ =>
    ⟨fun i j hij ↦ by rw [Fin.eq_zero i, Fin.eq_zero j] at hij; exact False.elim (lt_irrefl _ hij),
     fun _ ↦ by simp [macaulayBinomVal]⟩
  | d' + 2, c => by
    by_cases hc : c = 0
    · subst hc; exact ⟨fun _ _ hij ↦ by simpa [macaulayCascade] using hij,
        fun _ ↦ by simp [macaulayCascade]⟩
    · obtain ⟨_, hm_le, hm_lt⟩ := Nat.findGreatest_choose_spec d' hc
      set m := Nat.findGreatest (fun k ↦ k.choose (d' + 2) ≤ c) (c + d' + 2)
      set r := c - m.choose (d' + 2)
      have hpas : (m + 1).choose (d' + 2) = m.choose (d' + 1) + m.choose (d' + 2) :=
        Nat.choose_succ_succ m (d' + 1)
      have hr_lt : r < m.choose (d' + 1) := by omega
      obtain ⟨ih_mono, ih_val⟩ := strictMono_macaulayCascade_and_val (d' + 1) r
      have hval_r : macaulayBinomVal (d' + 1) (macaulayCascade (d' + 1) r) = r := ih_val (by omega)
      have hlast_lt : macaulayCascade (d' + 1) r (Fin.last d') < m := by
        by_contra! hge; have h1 := Nat.choose_le_choose (d' + 1) hge
        have h2 := Finset.single_le_sum (f := fun i : Fin (d' + 1) ↦
          (macaulayCascade (d' + 1) r i).choose (i.val + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last d'))
        rw [Fin.val_last] at h2; change _ ≤ macaulayBinomVal _ _ at h2; omega
      have heq_cas : macaulayCascade (d' + 2) c =
          Fin.snoc (α := fun _ ↦ ℕ) (macaulayCascade (d' + 1) r) m := by
        simp [macaulayCascade, hc, m, r]
      rw [heq_cas]
      exact ⟨snoc_strictMono ih_mono hlast_lt,
        fun _ ↦ by rw [macaulayBinomVal_snoc, hval_r]; exact Nat.sub_add_cancel hm_le⟩

/-- Every Macaulay cascade `macaulayCascade d c` is strictly increasing. -/
theorem strictMono_macaulayCascade (d c : ℕ) : StrictMono (macaulayCascade d c) :=
  (strictMono_macaulayCascade_and_val d c).1

/-- For `1 ≤ d`, `macaulayCascade d c` has `d`-binomial value `c`. -/
@[simp, grind =] theorem macaulayBinomVal_macaulayCascade {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    macaulayBinomVal d (macaulayCascade d c) = c :=
  (strictMono_macaulayCascade_and_val d c).2 hd

/-- **Uniqueness and existence of Macaulay `d`-binomial expansions**: for every `d ≥ 1` and
`c : ℕ`, there exists a unique strictly increasing tuple `a : Fin d → ℕ` with
`macaulayBinomVal d a = c`. -/
theorem existsUnique_macaulayCascade {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    ∃! a : Fin d → ℕ, StrictMono a ∧ macaulayBinomVal d a = c :=
  ⟨macaulayCascade d c, ⟨strictMono_macaulayCascade d c, macaulayBinomVal_macaulayCascade hd c⟩,
    fun _ ⟨ha, hval⟩ ↦ eq_of_strictMono_of_macaulayBinomVal_eq ha
      (strictMono_macaulayCascade d c) (hval.trans (macaulayBinomVal_macaulayCascade hd c).symm)⟩

/-- Any strictly increasing tuple `a : Fin d → ℕ` equals the canonical cascade of its
`d`-binomial value `macaulayBinomVal d a`. -/
theorem eq_macaulayCascade_of_strictMono {d : ℕ} {a : Fin d → ℕ}
    (ha : StrictMono a) : macaulayCascade d (macaulayBinomVal d a) = a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i; exact i.elim0
  · exact eq_of_strictMono_of_macaulayBinomVal_eq (strictMono_macaulayCascade d _) ha
      (macaulayBinomVal_macaulayCascade hd _)

/-- Order isomorphism between colexicographically ordered Macaulay `d`-cascades (`d ≥ 1`) and `ℕ`
given by `macaulayBinomVal d`. -/
noncomputable def macaulayCascadeOrderIso {d : ℕ} (hd : 1 ≤ d) :
    MacaulayCascade d ≃o ℕ :=
  StrictMono.orderIsoOfRightInverse
    (fun x ↦ macaulayBinomVal d (ofColex x.val)) (macaulayBinomVal_strictMono d)
    (fun c ↦ ⟨toColex (macaulayCascade d c), strictMono_macaulayCascade d c⟩)
    (fun c ↦ macaulayBinomVal_macaulayCascade hd c)

/-- Forward evaluation of `macaulayCascadeOrderIso hd` as `macaulayBinomVal d`. -/
@[simp, grind =]
theorem macaulayCascadeOrderIso_apply {d : ℕ} (hd : 1 ≤ d) (x : MacaulayCascade d) :
    macaulayCascadeOrderIso hd x = macaulayBinomVal d (ofColex x.val) := rfl

/-- Inverse evaluation of `macaulayCascadeOrderIso hd` as `macaulayCascade d`. -/
@[simp, grind =] theorem macaulayCascadeOrderIso_symm_apply {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    (macaulayCascadeOrderIso hd).symm c =
      ⟨toColex (macaulayCascade d c), strictMono_macaulayCascade d c⟩ := rfl

/-- The **Macaulay upper growth operator** $c^{\langle d \rangle} = \sum_{i = 0}^{d - 1}
\binom{a_i + 1}{i + 2}$ where $a$ is `macaulayCascade d c` (equal to `0` when `d = 0`). -/
def macaulayUpper (d c : ℕ) : ℕ := ∑ i : Fin d, (macaulayCascade d c i + 1).choose (i.val + 2)

/-- Definitional expansion of `Nat.macaulayUpper`. -/
theorem macaulayUpper_def (d c : ℕ) :
    macaulayUpper d c = ∑ i : Fin d, (macaulayCascade d c i + 1).choose (i.val + 2) := rfl

/-- The **Kruskal--Katona lower shadow operator** $\partial_d(c) = \sum_{i = 0}^{d - 1}
\binom{a_i}{i}'$, summing $\binom{a_i}{i}$ over active cascade indices $a_i \ge i + 1$. -/
def macaulayShadow (d c : ℕ) : ℕ :=
  ∑ i : Fin d, if i.val + 1 ≤ macaulayCascade d c i then (macaulayCascade d c i).choose i.val else 0

/-- Definitional expansion of `Nat.macaulayShadow`. -/
theorem macaulayShadow_def (d c : ℕ) :
    macaulayShadow d c = ∑ i : Fin d,
      if i.val + 1 ≤ macaulayCascade d c i then (macaulayCascade d c i).choose i.val else 0 := rfl

/-- The degree-`0` Macaulay upper growth of any `c` is `0`. -/
@[simp, grind =] theorem macaulayUpper_zero_left (c : ℕ) : macaulayUpper 0 c = 0 := by
  simp [macaulayUpper]

/-- The degree-`d` Macaulay upper growth of `0` is `0`. -/
@[simp, grind =] theorem macaulayUpper_zero_right (d : ℕ) : macaulayUpper d 0 = 0 := by
  simp [macaulayUpper]

/-- The degree-`0` Kruskal--Katona lower shadow of any `c` is `0`. -/
@[simp, grind =] theorem macaulayShadow_zero_left (c : ℕ) : macaulayShadow 0 c = 0 := by
  simp [macaulayShadow]

/-- The degree-`d` Kruskal--Katona lower shadow of `0` is `0`. -/
@[simp, grind =] theorem macaulayShadow_zero_right (d : ℕ) : macaulayShadow d 0 = 0 := by
  simp [macaulayShadow]

/-- The degree-`1` Macaulay upper growth of `c` is `(c + 1).choose 2`. -/
@[simp, grind =] theorem macaulayUpper_one (c : ℕ) : macaulayUpper 1 c = (c + 1).choose 2 := by
  simp [macaulayUpper]

/-- For `1 ≤ c`, the degree-`1` Kruskal--Katona lower shadow of `c` is `1`. -/
@[grind =] theorem macaulayShadow_one {c : ℕ} (hc : 1 ≤ c) : macaulayShadow 1 c = 1 := by
  simp [macaulayShadow, hc]

/-- Top-term cascade decomposition: for `d ≥ 1`, `m ≥ d + 1`, and `r < m.choose d`, the
`(d + 1)`-cascade of `m.choose (d + 1) + r` appends `m` to the `d`-cascade of `r`. -/
theorem macaulayCascade_choose_add {d m r : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m)
    (hr : r < m.choose d) :
    macaulayCascade (d + 1) (m.choose (d + 1) + r) =
      Fin.snoc (α := fun _ ↦ ℕ) (macaulayCascade d r) m := by
  have hmono_r := strictMono_macaulayCascade d r
  have hval_r := macaulayBinomVal_macaulayCascade hd r
  rcases d with _ | d'
  · omega
  have hlast_lt : macaulayCascade (d' + 1) r (Fin.last d') < m := by
    by_contra! hge; have h1 := Nat.choose_le_choose (d' + 1) hge
    have h2 := Finset.single_le_sum (f := fun i : Fin (d' + 1) ↦
      (macaulayCascade (d' + 1) r i).choose (i.val + 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last d'))
    rw [Fin.val_last] at h2; change _ ≤ macaulayBinomVal _ _ at h2; omega
  have hcand_mono := snoc_strictMono hmono_r hlast_lt
  have hcand_val : macaulayBinomVal (d' + 2)
      (Fin.snoc (α := fun _ ↦ ℕ) (macaulayCascade (d' + 1) r) m) = m.choose (d' + 2) + r := by
    rw [macaulayBinomVal_snoc, hval_r, add_comm]
  rw [← hcand_val, eq_macaulayCascade_of_strictMono hcand_mono]

/-- For `1 ≤ d` and `d ≤ m`, `(m.choose d)^{\langle d \rangle} = (m + 1).choose (d + 1)`. -/
@[grind =] theorem macaulayUpper_choose {d m : ℕ} (hd : 1 ≤ d) (hm : d ≤ m) :
    macaulayUpper d (m.choose d) = (m + 1).choose (d + 1) := by
  rcases d with _ | _ | d''
  · omega
  · simp
  · have hcas := macaulayCascade_choose_add (d := d'' + 1) (m := m) (r := 0) (by omega) hm
      (Nat.choose_pos (by omega))
    rw [add_zero] at hcas; rw [macaulayUpper, hcas, Fin.sum_univ_castSucc]; simp

/-- Top-term Pascal decomposition for `macaulayUpper`: when `1 ≤ d`, `d + 1 ≤ m`, and
`r < m.choose d`, `(m.choose (d + 1) + r)^{\langle d + 1 \rangle} =
(m + 1).choose (d + 2) + r^{\langle d \rangle}`. -/
theorem macaulayUpper_choose_add {d m r : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m)
    (hr : r < m.choose d) :
    macaulayUpper (d + 1) (m.choose (d + 1) + r) =
      (m + 1).choose (d + 2) + macaulayUpper d r := by
  rw [macaulayUpper, macaulayCascade_choose_add hd hm hr, Fin.sum_univ_castSucc]
  simp [macaulayUpper, add_comm]

/-- Top-term Pascal decomposition for `macaulayShadow`: when `1 ≤ d`, `d + 1 ≤ m`, and
`r < m.choose d`, $\partial_{d + 1}(\binom{m}{d + 1} + r) = \binom{m}{d} + \partial_d(r)$. -/
theorem macaulayShadow_choose_add {d m r : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m)
    (hr : r < m.choose d) :
    macaulayShadow (d + 1) (m.choose (d + 1) + r) =
      m.choose d + macaulayShadow d r := by
  rw [macaulayShadow, macaulayCascade_choose_add hd hm hr, Fin.sum_univ_castSucc]
  simp [macaulayShadow, hm, add_comm]

/-- For `1 ≤ d` and `d ≤ m`, $\partial_d(\binom{m}{d}) = \binom{m}{d - 1}$. -/
@[grind =] theorem macaulayShadow_choose {d m : ℕ} (hd : 1 ≤ d) (hm : d ≤ m) :
    macaulayShadow d (m.choose d) = m.choose (d - 1) := by
  rcases d with _ | _ | d''
  · omega
  · simpa using macaulayShadow_one hm
  · simpa using macaulayShadow_choose_add (d := d'' + 1) (m := m) (r := 0) (by omega) hm
      (Nat.choose_pos (by omega))

/-- Every nonnegative integer `c` is bounded above by `macaulayUpper d c` when `1 ≤ d`. -/
theorem self_le_macaulayUpper {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    c ≤ macaulayUpper d c := by
  conv_lhs => rw [← macaulayBinomVal_macaulayCascade hd c]
  rw [macaulayBinomVal, macaulayUpper]
  exact Finset.sum_le_sum fun i _ ↦ by rw [Nat.choose_succ_succ]; omega

/-- **Monotonicity of the Macaulay upper growth operator**: `Monotone (macaulayUpper d)`. -/
theorem macaulayUpper_mono (d : ℕ) : Monotone (macaulayUpper d) := by
  intro c₁ c₂ hc
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  set a := macaulayCascade d c₁
  set b := macaulayCascade d c₂
  have ha : StrictMono a := strictMono_macaulayCascade d c₁
  rcases (macaulayCascadeOrderIso hd).symm.strictMono hlt with ⟨r, hgt, hrlt⟩
  change a r < b r at hrlt
  let S_le : Finset (Fin d) := {i | i ≤ r}
  let S_gt : Finset (Fin d) := {i | r < i}
  have hunion : S_le ∪ S_gt = Finset.univ := by ext i; simp [S_le, S_gt, le_or_gt]
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp [S_le, S_gt] at h1 h2; omega
  rw [macaulayUpper, ← hunion, Finset.sum_union hdisj,
    macaulayUpper, ← hunion, Finset.sum_union hdisj]
  have htail : ∑ i ∈ S_gt, (a i + 1).choose (i.val + 2) =
      ∑ i ∈ S_gt, (b i + 1).choose (i.val + 2) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : a i = b i := hgt i (by simpa [S_gt] using hi)
      rw [hij]
  rw [htail, add_le_add_iff_right]
  by_cases hbr : b r < r.val + 1
  · rw [Finset.sum_eq_zero fun i hi ↦ Nat.choose_eq_zero_of_lt (show a i + 1 < i.val + 2 from ?_)]
    · exact Nat.zero_le _
    · have hir : i ≤ r := by simpa [S_le] using hi
      have hsub : a i + (r.val - i.val) ≤ a r := strictMono_le_sub ha hir
      have hir_val : i.val ≤ r.val := hir
      omega
  · push Not at hbr
    have hle_sum : ∑ i ∈ S_le, (a i + 1).choose (i.val + 2) ≤
        ∑ k ∈ Finset.range (r.val + 1), (b r - 1 - r.val + k + 1).choose (k + 2) := by
      rw [← sum_Iic_eq_range r (fun k ↦ (b r - 1 - r.val + k + 1).choose (k + 2))]
      refine Finset.sum_le_sum fun i hi ↦ Nat.choose_le_choose _ ?_
      have hir : i ≤ r := by simpa [S_le] using hi
      have hsub : a i + (r.val - i.val) ≤ a r := strictMono_le_sub ha hir
      have hir_val : i.val ≤ r.val := hir
      omega
    have hlt1 : ∑ k ∈ Finset.range (r.val + 1), (b r - 1 - r.val + k + 1).choose (k + 2) <
        (b r + 1).choose (r.val + 2) := by
      have h1 := sum_choose_shift_lt_succ r.val (b r - 1 - r.val)
      rwa [show b r - 1 - r.val + r.val + 2 = b r + 1 by omega] at h1
    have hle2 : (b r + 1).choose (r.val + 2) ≤ ∑ i ∈ S_le, (b i + 1).choose (i.val + 2) :=
      Finset.single_le_sum (f := fun i : Fin d ↦ (b i + 1).choose (i.val + 2))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    exact (hle_sum.trans hlt1.le).trans hle2

/-- **Monotonicity of the Kruskal--Katona lower shadow operator**: `Monotone (macaulayShadow d)`. -/
theorem macaulayShadow_mono : ∀ d : ℕ, Monotone (macaulayShadow d)
  | 0 => fun _ _ _ ↦ by simp
  | 1 => fun c₁ _ hc ↦ by
    rcases Nat.eq_zero_or_pos c₁ with rfl | hc₁
    · rw [macaulayShadow_zero_right]; exact Nat.zero_le _
    · rw [macaulayShadow_one hc₁, macaulayShadow_one (by omega)]
  | d' + 2 => fun c₁ c₂ hc ↦ by
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact le_rfl
    rcases Nat.eq_zero_or_pos c₁ with rfl | hc₁
    · rw [macaulayShadow_zero_right]; exact Nat.zero_le _
    obtain ⟨hm₁_ge, hm₁_le, hm₁_lt⟩ := Nat.findGreatest_choose_spec d' (by omega : c₁ ≠ 0)
    obtain ⟨hm₂_ge, hm₂_le, hm₂_lt⟩ := Nat.findGreatest_choose_spec d' (by omega : c₂ ≠ 0)
    set m₁ := Nat.findGreatest (fun k ↦ k.choose (d' + 2) ≤ c₁) (c₁ + d' + 2)
    set m₂ := Nat.findGreatest (fun k ↦ k.choose (d' + 2) ≤ c₂) (c₂ + d' + 2)
    set r₁ := c₁ - m₁.choose (d' + 2)
    set r₂ := c₂ - m₂.choose (d' + 2)
    have hpas₁ : (m₁ + 1).choose (d' + 2) = m₁.choose (d' + 1) + m₁.choose (d' + 2) :=
      Nat.choose_succ_succ m₁ (d' + 1)
    have hpas₂ : (m₂ + 1).choose (d' + 2) = m₂.choose (d' + 1) + m₂.choose (d' + 2) :=
      Nat.choose_succ_succ m₂ (d' + 1)
    have hr₁ : r₁ < m₁.choose (d' + 1) := by omega
    have hr₂ : r₂ < m₂.choose (d' + 1) := by omega
    have heq₁ : c₁ = m₁.choose (d' + 2) + r₁ := by omega
    have heq₂ : c₂ = m₂.choose (d' + 2) + r₂ := by omega
    rw [heq₁, heq₂, macaulayShadow_choose_add (by omega) hm₁_ge hr₁,
      macaulayShadow_choose_add (by omega) hm₂_ge hr₂]
    have hm_le : m₁ ≤ m₂ := by
      by_contra! hgt
      have hgt' : (m₂ + 1).choose (d' + 2) ≤ m₁.choose (d' + 2) := Nat.choose_le_choose (d' + 2) hgt
      omega
    rcases eq_or_lt_of_le hm_le with hmeq | hmlt
    · rw [hmeq] at heq₁ ⊢
      exact Nat.add_le_add_left (macaulayShadow_mono (d' + 1) (by omega)) _
    · have hsh₁ : macaulayShadow (d' + 1) r₁ ≤ m₁.choose d' :=
        (macaulayShadow_mono (d' + 1) hr₁.le).trans
          (macaulayShadow_choose (d := d' + 1) (m := m₁) (by omega) (by omega)).le
      have hpas : m₁.choose (d' + 1) + m₁.choose d' ≤ m₂.choose (d' + 1) := by
        rw [add_comm, ← Nat.choose_succ_succ m₁ d']; exact Nat.choose_le_choose _ hmlt
      omega

end Nat


namespace Finset

open scoped FinsetFamily

/-! ### 2. Numerical Kruskal--Katona shadow theorem -/
private lemma card_filter_val_lt {N m : ℕ} (hmn : m ≤ N) :
    #({x : Fin N | x.val < m} : Finset (Fin N)) = m := by
  have hbij : ({x : Fin N | x.val < m} : Finset (Fin N)) =
      (Finset.univ : Finset (Fin m)).map
        ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩,
          fun i j h ↦ by ext; simpa using congrArg Fin.val h⟩ := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.ext_iff]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma shadow_powersetCard_eq {α : Type*} [DecidableEq α] (S : Finset α) {d : ℕ}
    (hd : 1 ≤ d) (hS : d ≤ #S) :
    ∂ (powersetCard d S) = powersetCard (d - 1) S := by
  ext B; rw [mem_shadow_iff_insert_mem, mem_powersetCard]
  constructor
  · rintro ⟨a, haB, haS⟩
    rw [mem_powersetCard] at haS
    exact ⟨(subset_insert a B).trans haS.1, by have := card_insert_of_notMem haB; omega⟩
  · rintro ⟨hBS, hBcard⟩
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_sdiff_of_subset hBS]; omega : 0 < #(S \ B))
    rw [mem_sdiff] at ha
    exact ⟨a, ha.2, mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha.1, hBS⟩,
      by rw [card_insert_of_notMem ha.2]; omega⟩⟩

private lemma isInitSeg_powersetCard_lt {N m d : ℕ} :
    Colex.IsInitSeg (powersetCard d ({x : Fin N | x.val < m} : Finset (Fin N))) d := by
  refine ⟨Set.sized_powersetCard _ _, fun A B hA ⟨hBA, hBcard⟩ ↦ ?_⟩
  rw [mem_powersetCard] at hA ⊢
  refine ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩, hBcard⟩
  have hcolex : toColex (B.image Fin.val) ≤ toColex (A.image Fin.val) :=
    (Colex.toColex_image_le_toColex_image Fin.val_strictMono).mpr hBA.le
  refine Colex.forall_lt_mono hcolex ?_ x.val (mem_image_of_mem _ hx)
  intro y hy; obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp (hA.1 hz)).2

private lemma isInitSeg_union_lift {N m d : ℕ} (hm_lt_N : m < N)
    {𝒞' : Finset (Finset (Fin m))} (h𝒞'_init : Colex.IsInitSeg 𝒞' (d + 1)) :
    let emb : Fin m ↪ Fin N :=
      ⟨fun i ↦ ⟨i.val, lt_trans i.isLt hm_lt_N⟩, fun _ _ h ↦ by ext; simpa using congrArg Fin.val h⟩
    let xm : Fin N := ⟨m, hm_lt_N⟩
    have hxm_not : ∀ t : Finset (Fin m), xm ∉ t.map emb := fun t ↦ by
      simp only [mem_map, emb, xm, Fin.ext_iff]; rintro ⟨i, _, hi⟩; exact i.isLt.ne hi
    let liftMap : Finset (Fin m) ↪ Finset (Fin N) :=
      ⟨fun t ↦ insert xm (t.map emb), fun t₁ t₂ h ↦ map_injective emb (by
        simpa [erase_insert (hxm_not t₁), erase_insert (hxm_not t₂)] using
          congrArg (fun s ↦ s.erase xm) h)⟩
    Colex.IsInitSeg
      (powersetCard (d + 2) ({x : Fin N | x.val < m} : Finset (Fin N)) ∪ 𝒞'.map liftMap)
      (d + 2) := by
  intro emb xm hxm_not liftMap
  refine ⟨fun s hs ↦ ?_, fun s u hs ⟨hus, hucard⟩ ↦ ?_⟩
  · rcases mem_union.mp hs with hs₀ | hs₁
    · exact (mem_powersetCard.mp hs₀).2
    · obtain ⟨t, ht, rfl⟩ := mem_map.mp hs₁
      change #(insert xm (t.map emb)) = d + 2
      rw [card_insert_of_notMem (hxm_not t), card_map, h𝒞'_init.1 ht]
  · by_cases hlt_m : ∀ x ∈ u, x.val < m
    · exact mem_union_left _ (mem_powersetCard.mpr
        ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, hlt_m x hx⟩, hucard⟩)
    · push Not at hlt_m; obtain ⟨x₀, hx₀u, hx₀ge⟩ := hlt_m
      have hs₁ := (mem_union.mp hs).resolve_left fun hs₀ ↦ by
        have hcolex := (Colex.toColex_image_le_toColex_image Fin.val_strictMono).mpr hus.le
        refine hx₀ge.not_gt (Colex.forall_lt_mono hcolex (fun y hy ↦ ?_) x₀.val
          (mem_image_of_mem _ hx₀u))
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp ((mem_powersetCard.mp hs₀).1 hz)).2
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hs₁
      have hle_m : ∀ x ∈ u, x ≤ xm := Colex.forall_le_mono hus.le fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · obtain ⟨i, _, rfl⟩ := mem_map.mp hz'; exact Fin.le_def.mpr i.isLt.le
      have hxmu : xm ∈ u := le_antisymm (hle_m x₀ hx₀u) (Fin.le_def.mpr hx₀ge) ▸ hx₀u
      let u' : Finset (Fin m) :=
        {i : Fin m | (⟨i.val, lt_trans i.isLt hm_lt_N⟩ : Fin N) ∈ u.erase xm}
      have hu_eq : u = insert xm (u'.map emb) := by
        ext z; simp only [mem_insert, mem_map, u', mem_filter, mem_univ, true_and, emb]
        refine ⟨fun hzu ↦ ?_, fun h ↦ h.elim (fun hzx ↦ hzx ▸ hxmu)
          fun ⟨_, hi, hzeq⟩ ↦ hzeq ▸ mem_of_mem_erase hi⟩
        by_cases hzx : z = xm
        · exact Or.inl hzx
        · have hzle : z.val ≤ m := Fin.le_def.mp (hle_m z hzu)
          have hzne : z.val ≠ m := fun h ↦ hzx (Fin.ext h)
          exact Or.inr ⟨⟨z.val, by omega⟩, mem_erase.mpr ⟨hzx, hzu⟩, by ext; rfl⟩
      have hu'_card : #u' = d + 1 := by
        rw [hu_eq, card_insert_of_notMem (hxm_not u'), card_map] at hucard; omega
      have hsdiff : ∀ v : Finset (Fin m), insert xm (v.map emb) \ {xm} = v.map emb := fun v ↦ by
        ext y; simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_left hne,
          fun hy ↦ ⟨Or.inr hy, fun h ↦ hxm_not v (h ▸ hy)⟩⟩
      have hus' : toColex (u'.map emb) < toColex (t.map emb) := by
        rw [hu_eq] at hus
        change toColex (insert xm (u'.map emb)) < toColex (insert xm (t.map emb)) at hus
        rwa [← hsdiff u', ← hsdiff t, Colex.toColex_sdiff_lt_toColex_sdiff
          (singleton_subset_iff.mpr (mem_insert_self _ _))
          (singleton_subset_iff.mpr (mem_insert_self _ _))]
      have hemb_mono : StrictMono emb := fun _ _ hij ↦ hij
      have hu'_lt : toColex u' < toColex t := by
        simpa [map_eq_image, Colex.toColex_image_lt_toColex_image hemb_mono] using hus'
      exact mem_union_right _ (mem_map.mpr ⟨u', h𝒞'_init.2 ht ⟨hu'_lt, hu'_card⟩, hu_eq.symm⟩)

/-- **Sharpness of the Kruskal--Katona shadow bound**: for every `1 ≤ d` and `c ≤ N.choose d`,
there exists a colexicographic initial segment `𝒞` of `d`-subsets of `Fin N` of cardinality `c`
whose lower shadow has cardinality `Nat.macaulayShadow d c`. -/
theorem exists_isInitSeg_card_shadow_eq_macaulayShadow {N d c : ℕ} (hd : 1 ≤ d)
    (hc : c ≤ N.choose d) :
    ∃ 𝒞 : Finset (Finset (Fin N)),
      Colex.IsInitSeg 𝒞 d ∧ #𝒞 = c ∧ #(∂ 𝒞) = Nat.macaulayShadow d c := by
  induction d generalizing N c with
  | zero => omega
  | succ d' ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · exact ⟨∅, Colex.isInitSeg_empty, card_empty, by simp⟩
    rcases d' with _ | d''
    · have hcN : c ≤ N := by simpa using hc
      let S : Finset (Fin N) := {x : Fin N | x.val < c}
      have hcardS : #S = c := card_filter_val_lt hcN
      refine ⟨powersetCard 1 S, isInitSeg_powersetCard_lt, ?_, ?_⟩
      · rw [card_powersetCard, hcardS, Nat.choose_one_right]
      · rw [shadow_powersetCard_eq S le_rfl (by omega), card_powersetCard, Nat.sub_self,
          Nat.choose_zero_right, Nat.macaulayShadow_one hc_pos]
    · rcases eq_or_lt_of_le hc with rfl | hc_lt
      · have hdN : d'' + 2 ≤ N := by
          by_contra! hgt
          have h0 : N.choose (d'' + 2) = 0 := Nat.choose_eq_zero_of_lt hgt
          change 0 < N.choose (d'' + 2) at hc_pos; omega
        let S : Finset (Fin N) := {x : Fin N | x.val < N}
        have hSu : S = univ := by ext x; simp [S]
        refine ⟨powersetCard (d'' + 2) S, isInitSeg_powersetCard_lt, ?_, ?_⟩
        · rw [hSu, card_powersetCard, card_fin]
        · rw [hSu, shadow_powersetCard_eq univ (by omega) (by rw [card_fin]; exact hdN),
            card_powersetCard, card_fin, Nat.macaulayShadow_choose (by omega) hdN]
      · change c < N.choose (d'' + 2) at hc_lt
        obtain ⟨hdm, hm_le, hm_lt_succ⟩ := Nat.findGreatest_choose_spec d'' (by omega : c ≠ 0)
        set m := Nat.findGreatest (fun k ↦ k.choose (d'' + 2) ≤ c) (c + d'' + 2)
        have hm_lt_N : m < N := by
          by_contra! hge; have := Nat.choose_le_choose (d'' + 2) hge; omega
        set r := c - m.choose (d'' + 2)
        have hpas : (m + 1).choose (d'' + 2) = m.choose (d'' + 1) + m.choose (d'' + 2) :=
          Nat.choose_succ_succ m (d'' + 1)
        have hr_lt : r < m.choose (d'' + 1) := by omega
        obtain ⟨𝒞', h𝒞'_init, h𝒞'_card, h𝒞'_sh⟩ := ih (N := m) (c := r) (by omega) hr_lt.le
        let emb : Fin m ↪ Fin N :=
          ⟨fun i ↦ ⟨i.val, lt_trans i.isLt hm_lt_N⟩,
            fun i j h ↦ by ext; simpa using congrArg Fin.val h⟩
        let xm : Fin N := ⟨m, hm_lt_N⟩
        have hxm_not : ∀ t : Finset (Fin m), xm ∉ t.map emb := fun t ↦ by
          simp only [mem_map, emb, xm, Fin.ext_iff]; rintro ⟨i, _, hi⟩; exact i.isLt.ne hi
        let liftMap : Finset (Fin m) ↪ Finset (Fin N) :=
          ⟨fun t ↦ insert xm (t.map emb), fun t₁ t₂ h ↦ map_injective emb (by
            simpa [erase_insert (hxm_not t₁), erase_insert (hxm_not t₂)] using
              congrArg (fun s ↦ s.erase xm) h)⟩
        let subM : Finset (Fin N) := {x : Fin N | x.val < m}
        let 𝒞₀ := powersetCard (d'' + 2) subM
        let 𝒞₁ := 𝒞'.map liftMap
        have hdisj : Disjoint 𝒞₀ 𝒞₁ := disjoint_left.mpr fun _ hs₀ hs₁ ↦ by
          obtain ⟨t, _, rfl⟩ := mem_map.mp hs₁
          exact lt_irrefl m (mem_filter.mp ((mem_powersetCard.mp hs₀).1 (mem_insert_self xm _))).2
        have hsubM_sh : ∂ 𝒞₀ = powersetCard (d'' + 1) subM :=
          shadow_powersetCard_eq subM (by omega) (by rw [card_filter_val_lt hm_lt_N.le]; exact hdm)
        refine ⟨𝒞₀ ∪ 𝒞₁, isInitSeg_union_lift hm_lt_N h𝒞'_init, ?_, ?_⟩
        · rw [card_union_of_disjoint hdisj, card_powersetCard, card_filter_val_lt hm_lt_N.le,
            card_map, h𝒞'_card]; omega
        · have hsh_eq : ∂ (𝒞₀ ∪ 𝒞₁) = powersetCard (d'' + 1) subM ∪ (∂ 𝒞').map liftMap := by
            ext B; rw [mem_shadow_iff_insert_mem, mem_union]
            constructor
            · rintro ⟨a, haB, haU⟩
              rcases mem_union.mp haU with ha₀ | ha₁
              · exact Or.inl (hsubM_sh ▸ mem_shadow_iff_insert_mem.mpr ⟨a, haB, ha₀⟩)
              · obtain ⟨t, ht, hta⟩ := mem_map.mp ha₁
                change insert xm (t.map emb) = insert a B at hta
                by_cases haxm : a = xm
                · subst haxm; left
                  have hBeq : B = t.map emb := by
                    simpa [erase_insert (hxm_not t), erase_insert haB] using
                      congrArg (fun s ↦ s.erase xm) hta.symm
                  rw [hBeq, mem_powersetCard]
                  refine ⟨fun z hz ↦ ?_, by rw [card_map, h𝒞'_init.1 ht]⟩
                  obtain ⟨i, _, rfl⟩ := mem_map.mp hz; exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
                · right
                  have hxmB : xm ∈ B := (mem_insert.mp (hta ▸ mem_insert_self xm _)).resolve_left
                    (Ne.symm haxm)
                  obtain ⟨ia, hia_t, rfl⟩ := mem_map.mp
                    ((mem_insert.mp (hta.symm ▸ mem_insert_self a B)).resolve_left haxm)
                  refine mem_map.mpr ⟨t.erase ia, mem_shadow_iff_insert_mem.mpr
                    ⟨ia, notMem_erase ia t, by rwa [insert_erase hia_t]⟩, ?_⟩
                  change insert xm ((t.erase ia).map emb) = B
                  ext z; simp only [mem_insert, mem_map]
                  refine ⟨?_, fun hzB ↦ ?_⟩
                  · rintro (rfl | ⟨j, hj, rfl⟩)
                    · exact hxmB
                    · have hmem_ins : emb j ∈ insert (emb ia) B :=
                        hta ▸ mem_insert_of_mem (mem_map_of_mem emb (mem_of_mem_erase hj))
                      exact (mem_insert.mp hmem_ins).resolve_left
                        (emb.injective.ne (ne_of_mem_erase hj))
                  · by_cases hzx : z = xm
                    · exact Or.inl hzx
                    · obtain ⟨j, hjt, rfl⟩ := mem_map.mp
                        ((mem_insert.mp (hta.symm ▸ mem_insert_of_mem hzB)).resolve_left hzx)
                      exact Or.inr ⟨j, mem_erase.mpr ⟨fun h ↦ haB (h ▸ hzB), hjt⟩, rfl⟩
            · rintro (hB₀ | hB₁)
              · obtain ⟨a, haB, ha₀⟩ := mem_shadow_iff_insert_mem.mp (hsubM_sh.symm ▸ hB₀)
                exact ⟨a, haB, mem_union_left _ ha₀⟩
              · obtain ⟨u', hu', rfl⟩ := mem_map.mp hB₁
                obtain ⟨ia, hia, hia_mem⟩ := mem_shadow_iff_insert_mem.mp hu'
                have ha_not : emb ia ∉ insert xm (u'.map emb) := by
                  rw [mem_insert, not_or]
                  refine ⟨fun h ↦ ia.isLt.ne (congrArg Fin.val h), ?_⟩
                  rw [mem_map]; rintro ⟨j, hj, hjia⟩; exact hia (emb.injective hjia ▸ hj)
                refine ⟨emb ia, ha_not, mem_union_right _ (mem_map.mpr ⟨insert ia u', hia_mem, ?_⟩)⟩
                change insert xm ((insert ia u').map emb) = insert (emb ia) (insert xm (u'.map emb))
                rw [map_insert, insert_comm]
          have hdisj_sh : Disjoint (powersetCard (d'' + 1) subM) ((∂ 𝒞').map liftMap) :=
            disjoint_left.mpr fun _ hB₀ hB₁ ↦ by
              obtain ⟨_, _, rfl⟩ := mem_map.mp hB₁
              exact lt_irrefl m
                (mem_filter.mp ((mem_powersetCard.mp hB₀).1 (mem_insert_self xm _))).2
          rw [hsh_eq, card_union_of_disjoint hdisj_sh, card_powersetCard,
            card_filter_val_lt hm_lt_N.le, card_map, h𝒞'_sh,
            show c = m.choose (d'' + 2) + r by omega,
            Nat.macaulayShadow_choose_add (by omega) hdm hr_lt]

/-- **Numerical Kruskal--Katona shadow theorem**: for any `1 ≤ d` and any `d`-uniform family
`𝒜 : Finset (Finset (Fin N))`, `Nat.macaulayShadow d #𝒜 ≤ #(∂ 𝒜)`. -/
theorem macaulayShadow_card_le_card_shadow {N d : ℕ} (hd : 1 ≤ d)
    {𝒜 : Finset (Finset (Fin N))} (h𝒜 : (𝒜 : Set (Finset (Fin N))).Sized d) :
    Nat.macaulayShadow d #𝒜 ≤ #(∂ 𝒜) := by
  have hcard : #𝒜 ≤ N.choose d := by
    simpa [card_powersetCard, card_fin] using card_le_card
      (show 𝒜 ⊆ powersetCard d univ from fun s hs ↦ mem_powersetCard.mpr ⟨subset_univ _, h𝒜 hs⟩)
  obtain ⟨𝒞, h𝒞_init, h𝒞_card, h𝒞_sh⟩ := exists_isInitSeg_card_shadow_eq_macaulayShadow hd hcard
  exact h𝒞_sh ▸ kruskal_katona h𝒜 h𝒞_card.le h𝒞_init

end Finset

namespace Nat

/-! ### 3. Gotzmann's binomial persistence formula and Hilbert polynomial -/

/-- Numerical evaluation of the Gotzmann Hilbert polynomial attached to `b : Fin r → ℕ` at degree
`m : ℕ`: $\sum_{j = 0}^{r - 1} \binom{m + b_j - (j + 1)}{b_j - 1}$. -/
def gotzmannEval {r : ℕ} (b : Fin r → ℕ) (m : ℕ) : ℕ :=
  ∑ j : Fin r, (m + b j - (j.val + 1)).choose (b j - 1)

/-- Definitional expansion of `Nat.gotzmannEval`. -/
theorem gotzmannEval_def {r : ℕ} (b : Fin r → ℕ) (m : ℕ) :
    gotzmannEval b m = ∑ j : Fin r, (m + b j - (j.val + 1)).choose (b j - 1) := rfl

/-- The Gotzmann numerical evaluation of an empty parameter tuple is `0`. -/
@[simp, grind =] theorem gotzmannEval_zero_len (b : Fin 0 → ℕ) (m : ℕ) : gotzmannEval b m = 0 := by
  simp [gotzmannEval]

private def gotzmannCascadeFun {r m : ℕ} (b : Fin r → ℕ) (hm : r ≤ m) (i : Fin m) : ℕ :=
  if h : i.val < m - r then i.val
  else
    let j : Fin r := ⟨m - 1 - i.val, by omega⟩
    m + b j - (j.val + 1)

private lemma strictMono_gotzmannCascadeFun {r m : ℕ} (b : Fin r → ℕ) (hb_anti : Antitone b)
    (hb_pos : ∀ j, 1 ≤ b j) (hm : r ≤ m) :
    StrictMono (gotzmannCascadeFun b hm) := by
  intro i₁ i₂ hi
  have hilt : i₁.val < i₂.val := hi
  by_cases h1 : i₁.val < m - r
  · by_cases h2 : i₂.val < m - r
    · simp [gotzmannCascadeFun, h1, h2, hilt]
    · simp only [gotzmannCascadeFun, h1, h2, ↓reduceDIte]
      let j₂ : Fin r := ⟨m - 1 - i₂.val, by omega⟩
      have hbj₂ : 1 ≤ b j₂ := hb_pos j₂
      have hj₂ : j₂.val = m - 1 - i₂.val := rfl
      change i₁.val < m + b j₂ - (j₂.val + 1); omega
  · have h2 : ¬ i₂.val < m - r := by omega
    simp only [gotzmannCascadeFun, h1, h2, ↓reduceDIte]
    let j₁ : Fin r := ⟨m - 1 - i₁.val, by omega⟩
    let j₂ : Fin r := ⟨m - 1 - i₂.val, by omega⟩
    have hble : b j₁ ≤ b j₂ := hb_anti (Fin.le_def.mpr (by simp [j₁, j₂]; omega))
    have hbj₁ : 1 ≤ b j₁ := hb_pos j₁
    have hj₁ : j₁.val = m - 1 - i₁.val := rfl
    have hj₂ : j₂.val = m - 1 - i₂.val := rfl
    change m + b j₁ - (j₁.val + 1) < m + b j₂ - (j₂.val + 1); omega

private lemma sum_gotzmannCascade_split {r m : ℕ} (hm : r ≤ m) (f : Fin m → ℕ) (g : Fin r → ℕ)
    (h0 : ∀ i : Fin m, i.val < m - r → f i = 0)
    (hge : ∀ (i : Fin m) (hi : m - r ≤ i.val), f i = g ⟨m - 1 - i.val, by omega⟩) :
    ∑ i : Fin m, f i = ∑ j : Fin r, g j := by
  let S_lt : Finset (Fin m) := {i | i.val < m - r}
  let S_ge : Finset (Fin m) := {i | m - r ≤ i.val}
  have hunion : S_lt ∪ S_ge = Finset.univ := by
    ext i; simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge i.val (m - r)⟩
  have hdisj : Disjoint S_lt S_ge :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp [S_lt, S_ge] at h1 h2; omega
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_eq_zero (fun i hi ↦ h0 i (by simpa [S_lt] using hi)), zero_add]
  exact Finset.sum_bij (fun i hi ↦ (⟨m - 1 - i.val, by simp [S_ge] at hi; omega⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val heq; simp only at hv; ext; omega)
    (fun j _ ↦ ⟨⟨m - 1 - j.val, by omega⟩,
      by simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      by ext; simp; omega⟩)
    (fun i hi ↦ hge i (by simpa [S_ge] using hi))

private lemma macaulayBinomVal_gotzmannCascadeFun {r m : ℕ} (b : Fin r → ℕ)
    (hb_pos : ∀ j, 1 ≤ b j) (hm : r ≤ m) :
    macaulayBinomVal m (gotzmannCascadeFun b hm) = gotzmannEval b m := by
  refine sum_gotzmannCascade_split hm _ _ (fun i hilt ↦ by simp [gotzmannCascadeFun, hilt])
    fun i hige ↦ ?_
  have hilt : ¬ i.val < m - r := by omega
  simp only [gotzmannCascadeFun, hilt, ↓reduceDIte]
  let j : Fin r := ⟨m - 1 - i.val, by omega⟩
  have hbj : 1 ≤ b j := hb_pos j
  have hjv : j.val = m - 1 - i.val := rfl
  change (m + b j - (j.val + 1)).choose (i.val + 1) = (m + b j - (j.val + 1)).choose (b j - 1)
  exact Nat.choose_symm_of_eq_add (by omega)

/-- **Gotzmann's binomial persistence identity**: for any nonincreasing positive sequence
`b : Fin r → ℕ` and every degree `m ≥ r`, `Nat.macaulayUpper m (gotzmannEval b m) =
gotzmannEval b (m + 1)`. -/
theorem macaulayUpper_gotzmannEval {r m : ℕ} {b : Fin r → ℕ} (hb_anti : Antitone b)
    (hb_pos : ∀ j, 1 ≤ b j) (hm : r ≤ m) :
    macaulayUpper m (gotzmannEval b m) = gotzmannEval b (m + 1) := by
  have hcas : macaulayCascade m (gotzmannEval b m) = gotzmannCascadeFun b hm := by
    rw [← macaulayBinomVal_gotzmannCascadeFun b hb_pos hm]
    exact eq_macaulayCascade_of_strictMono (strictMono_gotzmannCascadeFun b hb_anti hb_pos hm)
  rw [macaulayUpper, hcas, gotzmannEval]
  refine sum_gotzmannCascade_split hm _ _ (fun i hilt ↦ by simp [gotzmannCascadeFun, hilt])
    fun i hige ↦ ?_
  have hilt : ¬ i.val < m - r := by omega
  simp only [gotzmannCascadeFun, hilt, ↓reduceDIte]
  let j : Fin r := ⟨m - 1 - i.val, by omega⟩
  have hbj : 1 ≤ b j := hb_pos j
  have hjv : j.val = m - 1 - i.val := rfl
  have heq : m + b j - (j.val + 1) + 1 = (m + 1) + b j - (j.val + 1) := by omega
  change (m + b j - (j.val + 1) + 1).choose (i.val + 2) =
    ((m + 1) + b j - (j.val + 1)).choose (b j - 1)
  rw [heq]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Number of active positive terms in `macaulayCascade d c`, i.e., indices `i : Fin d` with
`i.val + 1 ≤ macaulayCascade d c i`. -/
def gotzmannParamLen (d c : ℕ) : ℕ :=
  ({i : Fin d | i.val + 1 ≤ macaulayCascade d c i} : Finset (Fin d)).card

/-- Definitional expansion of `Nat.gotzmannParamLen`. -/
theorem gotzmannParamLen_def (d c : ℕ) :
    gotzmannParamLen d c =
      ({i : Fin d | i.val + 1 ≤ macaulayCascade d c i} : Finset (Fin d)).card := rfl

/-- The number of active terms `gotzmannParamLen d c` is at most `d`. -/
theorem gotzmannParamLen_le (d c : ℕ) : gotzmannParamLen d c ≤ d := by
  simpa [gotzmannParamLen] using
    Finset.card_le_univ ({i : Fin d | i.val + 1 ≤ macaulayCascade d c i} : Finset (Fin d))

/-- The minimal cascade of `0` has no active terms, so `gotzmannParamLen d 0 = 0`. -/
@[simp, grind =] theorem gotzmannParamLen_zero_right (d : ℕ) : gotzmannParamLen d 0 = 0 := by
  simp [gotzmannParamLen]

/-- Converse Gotzmann parameter tuple `b : Fin (gotzmannParamLen d c) → ℕ` attached to `(d, c)`,
defined by `b_j = a_{d - 1 - j} - (d - 1 - j)` where `a = macaulayCascade d c`. -/
def gotzmannParam (d c : ℕ) (j : Fin (gotzmannParamLen d c)) : ℕ :=
  let idx : Fin d := ⟨d - 1 - j.val, by have := gotzmannParamLen_le d c; omega⟩
  macaulayCascade d c idx - idx.val

/-- Definitional expansion of `Nat.gotzmannParam`. -/
theorem gotzmannParam_def (d c : ℕ) (j : Fin (gotzmannParamLen d c)) :
    gotzmannParam d c j =
      macaulayCascade d c ⟨d - 1 - j.val, by have := gotzmannParamLen_le d c; omega⟩ -
        (d - 1 - j.val) := rfl

private lemma active_cascades_iff (d c : ℕ) (i : Fin d) :
    i.val + 1 ≤ macaulayCascade d c i ↔ d - gotzmannParamLen d c ≤ i.val := by
  have ha := strictMono_macaulayCascade d c
  have hmono : ∀ i₁ i₂ : Fin d, i₁ ≤ i₂ →
      i₁.val + 1 ≤ macaulayCascade d c i₁ → i₂.val + 1 ≤ macaulayCascade d c i₂ := by
    intro i₁ i₂ hle hi₁
    have hsub := strictMono_le_sub ha hle
    have hval : i₁.val ≤ i₂.val := hle
    omega
  set A : Finset (Fin d) := {x : Fin d | x.val + 1 ≤ macaulayCascade d c x}
  set B : Finset (Fin d) := {x : Fin d | d - gotzmannParamLen d c ≤ x.val}
  have hcardB : B.card = A.card := by
    have hle : gotzmannParamLen d c ≤ d := gotzmannParamLen_le d c
    have hbij : B.card = (Finset.Ico (d - gotzmannParamLen d c) d).card :=
      Finset.card_bij (fun x _ ↦ x.val)
        (fun x hx ↦ Finset.mem_Ico.mpr ⟨by simpa [B] using hx, x.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico, Nat.sub_sub_self hle, gotzmannParamLen_def]
  have heq : A = B := by
    by_cases hsub : A ⊆ B
    · exact Finset.eq_of_subset_of_card_le hsub hcardB.le
    · exfalso
      obtain ⟨i₀, hi₀A, hi₀B⟩ := Finset.not_subset.mp hsub
      have hlt₀ : ¬ d - gotzmannParamLen d c ≤ i₀.val := by simpa [B] using hi₀B
      have hins : insert i₀ B ⊆ A := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hi₀A
        · have hxge : d - gotzmannParamLen d c ≤ x.val := by simpa [B] using hxB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmono i₀ x (Fin.le_def.mpr (by omega)) (Finset.mem_filter.mp hi₀A).2⟩
      have hcard_ins : (insert i₀ B).card ≤ A.card := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hi₀B, hcardB] at hcard_ins; omega
  have hmem := Finset.ext_iff.mp heq i
  simpa [A, B] using hmem

/-- `gotzmannParam d c` is nonincreasing (`Antitone`). -/
theorem antitone_gotzmannParam (d c : ℕ) : Antitone (gotzmannParam d c) := by
  intro j₁ j₂ hj
  have hjv : j₁.val ≤ j₂.val := hj
  have hlen := gotzmannParamLen_le d c
  let i₁ : Fin d := ⟨d - 1 - j₁.val, by omega⟩
  let i₂ : Fin d := ⟨d - 1 - j₂.val, by omega⟩
  have hle : i₂ ≤ i₁ := Fin.le_def.mpr (by simp [i₁, i₂]; omega)
  have hsub := strictMono_le_sub (strictMono_macaulayCascade d c) hle
  simp only [gotzmannParam, i₁, i₂] at hsub ⊢; omega

/-- Every entry of `gotzmannParam d c` is at least `1`. -/
theorem one_le_gotzmannParam (d c : ℕ) (j : Fin (gotzmannParamLen d c)) :
    1 ≤ gotzmannParam d c j := by
  have hlen := gotzmannParamLen_le d c
  let idx : Fin d := ⟨d - 1 - j.val, by omega⟩
  have hge : idx.val + 1 ≤ macaulayCascade d c idx :=
    (active_cascades_iff d c idx).mpr (by simp [idx]; omega)
  simp only [gotzmannParam, idx] at hge ⊢; omega

/-- Converse Gotzmann evaluation at `d`: for `1 ≤ d`, `gotzmannEval (gotzmannParam d c) d = c`. -/
@[simp, grind =] theorem gotzmannEval_gotzmannParam_self {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    gotzmannEval (gotzmannParam d c) d = c := by
  have hlen := gotzmannParamLen_le d c
  have hc_cas : gotzmannCascadeFun (gotzmannParam d c) hlen = macaulayCascade d c := by
    ext i
    by_cases hilt : i.val < d - gotzmannParamLen d c
    · have hnot : ¬ (i.val + 1 ≤ macaulayCascade d c i) := by
        rw [active_cascades_iff d c i]; omega
      have hge' : i.val ≤ macaulayCascade d c i :=
        strictMono_ge_index (strictMono_macaulayCascade d c) i
      simp only [gotzmannCascadeFun, hilt, ↓reduceDIte]; omega
    · simp only [gotzmannCascadeFun, hilt, ↓reduceDIte]
      let j : Fin (gotzmannParamLen d c) := ⟨d - 1 - i.val, by omega⟩
      have hidx : (⟨d - 1 - j.val, by omega⟩ : Fin d) = i := by ext; simp [j]; omega
      have hgp : gotzmannParam d c j = macaulayCascade d c i - i.val := by
        rw [gotzmannParam_def, hidx]; congr 1; simp [j]; omega
      have hge : i.val + 1 ≤ macaulayCascade d c i :=
        (active_cascades_iff d c i).mpr (by omega)
      change d + gotzmannParam d c j - (j.val + 1) = macaulayCascade d c i
      have hjv : j.val = d - 1 - i.val := rfl
      rw [hgp, hjv]; omega
  rw [← macaulayBinomVal_gotzmannCascadeFun (gotzmannParam d c) (one_le_gotzmannParam d c) hlen,
    hc_cas, macaulayBinomVal_macaulayCascade hd c]

/-- Converse Gotzmann persistence across all degrees `m ≥ d`:
`macaulayUpper m (gotzmannEval (gotzmannParam d c) m) =
gotzmannEval (gotzmannParam d c) (m + 1)`. -/
theorem macaulayUpper_gotzmannEval_gotzmannParam {d m : ℕ} (c : ℕ) (hdm : d ≤ m) :
    macaulayUpper m (gotzmannEval (gotzmannParam d c) m) =
      gotzmannEval (gotzmannParam d c) (m + 1) :=
  macaulayUpper_gotzmannEval (antitone_gotzmannParam d c) (one_le_gotzmannParam d c)
    ((gotzmannParamLen_le d c).trans hdm)

/-- Converse Gotzmann evaluation at `d + 1`: for `1 ≤ d`,
`gotzmannEval (gotzmannParam d c) (d + 1) = macaulayUpper d c`. -/
@[simp, grind =] theorem gotzmannEval_gotzmannParam_succ {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    gotzmannEval (gotzmannParam d c) (d + 1) = macaulayUpper d c := by
  rw [← macaulayUpper_gotzmannEval_gotzmannParam c le_rfl, gotzmannEval_gotzmannParam_self hd c]

end Nat

namespace Polynomial

/-- The **Gotzmann Hilbert polynomial** in `F[X]` attached to `b : Fin r → ℕ`:
$\sum_{j = 0}^{r - 1} \mathrm{preHilbertPoly}_F(b_j - 1, j)$. -/
noncomputable def gotzmannPoly (F : Type*) [Field F] {r : ℕ} (b : Fin r → ℕ) : F[X] :=
  ∑ j : Fin r, Polynomial.preHilbertPoly F (b j - 1) j.val

/-- Definitional expansion of `Polynomial.gotzmannPoly`. -/
theorem gotzmannPoly_def (F : Type*) [Field F] {r : ℕ} (b : Fin r → ℕ) :
    gotzmannPoly F b = ∑ j : Fin r, Polynomial.preHilbertPoly F (b j - 1) j.val := rfl

/-- The Gotzmann Hilbert polynomial of an empty parameter tuple is `0`. -/
@[simp, grind =] theorem gotzmannPoly_zero_len (F : Type*) [Field F] (b : Fin 0 → ℕ) :
    gotzmannPoly F b = 0 := by simp [gotzmannPoly]

/-- Over a characteristic-zero field `F`, evaluating `gotzmannPoly F b` at `(m : F)` for `r ≤ m`
and positive parameters `b` recovers `Nat.gotzmannEval b m`. -/
theorem eval_gotzmannPoly_natCast (F : Type*) [Field F] [CharZero F] {r : ℕ}
    (b : Fin r → ℕ) (hb_pos : ∀ j, 1 ≤ b j) {m : ℕ} (hm : r ≤ m) :
    (gotzmannPoly F b).eval (m : F) = (Nat.gotzmannEval b m : F) := by
  rw [gotzmannPoly, Polynomial.eval_finsetSum, Nat.gotzmannEval, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj := hb_pos j
  have hj : j.val < m := lt_of_lt_of_le j.isLt hm
  rw [Polynomial.preHilbertPoly_eq_choose_add_sub F (b j - 1) (by omega),
    show m + (b j - 1) - j.val = m + b j - (j.val + 1) by omega]

end Polynomial
