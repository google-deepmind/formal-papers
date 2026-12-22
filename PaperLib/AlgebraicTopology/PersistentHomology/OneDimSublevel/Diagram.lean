module

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance
public import PaperLib.AlgebraicTopology.PersistentHomology.PlanarBottleneck.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Persistence Diagrams, Rectangle Counts, Bottleneck Limit Closure, and Separation Bounds

This module defines planar persistence diagrams (`AlgebraicTopology.LocallyFiniteDiagram`) as
multiplicity functions on $\mathbb{R} \times \mathbb{R}$ supported strictly above the diagonal with
finitely many points above any positive persistence threshold, develops their additive monoid
structure, slot expansion, diagonal-padded bottleneck matching, rectangle counts (`rectCount`),
uniqueness from rectangle counts (`eq_of_rectCount_eq`), limit matching closures
(`isDiagBottleneckMatched_of_tendsto`, `isBottleneckMatched_of_tendsto`), and
multiplicity-divisibility separation lower bounds (`le_of_not_dvd_mult`).

## Main declarations

- `AlgebraicTopology.LocallyFiniteDiagram`, `AlgebraicTopology.LocallyFiniteDiagram.supp`,
  `AlgebraicTopology.LocallyFiniteDiagram.Slot`, `AlgebraicTopology.LocallyFiniteDiagram.point`,
  `AlgebraicTopology.IsBottleneckMatched`: persistence diagrams, expanded slots, and bottleneck
  matching.
- `AlgebraicTopology.LocallyFiniteDiagram.rectCount`, `AlgebraicTopology.eq_of_rectCount_eq`:
  persistent Betti rectangle counts and uniqueness of persistence diagrams.
- `AlgebraicTopology.isDiagBottleneckMatched_of_tendsto`,
  `AlgebraicTopology.isBottleneckMatched_of_tendsto`,
  `AlgebraicTopology.eq_of_isBottleneckMatched_zero`: limit closure of bottleneck matchings.
- `AlgebraicTopology.le_of_not_dvd_mult`: separation lower bound from multiplicity divisibility.

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Persistence diagrams, algebraic operations, and slot expansion -/

/-- Planar persistence diagram represented by its integer multiplicity function
$\langle p \rangle_D \in \mathbb{N}$ on $\mathbb{R} \times \mathbb{R}$, supported strictly above
the diagonal ($b < d$) and locally finite away from the diagonal. -/
@[ext]
structure LocallyFiniteDiagram where
  /-- Multiplicity $\langle p \rangle_D$ of $p = (b, d) \in \mathbb{R} \times \mathbb{R}$. -/
  mult : ℝ × ℝ → ℕ
  /-- Every point with positive multiplicity lies strictly above the diagonal. -/
  lt_of_mult_pos : ∀ p, 0 < mult p → p.1 < p.2
  /-- For every $\varepsilon > 0$, only finitely many off-diagonal points have persistence
  $d - b > \varepsilon$. -/
  finite_pers_gt : ∀ ε > 0, {p : ℝ × ℝ | ε < p.2 - p.1 ∧ 0 < mult p}.Finite

namespace LocallyFiniteDiagram

/-- Off-diagonal support $\{p \in \mathbb{R} \times \mathbb{R} \mid 0 < \langle p \rangle_D\}$
of a persistence diagram $D$. -/
def supp (D : LocallyFiniteDiagram) : Set (ℝ × ℝ) := {p | 0 < D.mult p}

/-- Membership in `D.supp` characterizes positive multiplicity. -/
@[simp, grind =]
lemma mem_supp_iff (D : LocallyFiniteDiagram) (p : ℝ × ℝ) : p ∈ D.supp ↔ 0 < D.mult p := Iff.rfl

/-- Points in `D.supp` lie strictly above the diagonal. -/
lemma lt_of_mem_supp {D : LocallyFiniteDiagram} {p : ℝ × ℝ} (hp : p ∈ D.supp) : p.1 < p.2 :=
  D.lt_of_mult_pos p hp

/-- For every $\varepsilon > 0$, `{p ∈ D.supp | ε < p.2 - p.1}` is finite. -/
lemma finite_supp_pers_gt (D : LocallyFiniteDiagram) (ε : ℝ) (hε : 0 < ε) :
    {p ∈ D.supp | ε < p.2 - p.1}.Finite :=
  (D.finite_pers_gt ε hε).subset fun _ ⟨hp, hpers⟩ ↦ ⟨hpers, hp⟩

/-- For every $\delta > 0$, `{p ∈ D.supp | δ < dist p (diagonalProj p)}` is finite. -/
lemma finite_supp_dist_diagonalProj_gt (D : LocallyFiniteDiagram) (δ : ℝ) (hδ : 0 < δ) :
    {p ∈ D.supp | δ < dist p (diagonalProj p)}.Finite := by
  refine (D.finite_supp_pers_gt (2 * δ) (by linarith)).subset fun p ⟨hp, hdist⟩ ↦ ⟨hp, ?_⟩
  rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr (D.lt_of_mem_supp hp))] at hdist
  linarith

/-- Expanded slot index type $\Sigma_{p \in \mathbb{R}^2} \mathrm{Fin}(\langle p \rangle_D)$
of a persistence diagram $D$. -/
def Slot (D : LocallyFiniteDiagram) : Type := Σ p : ℝ × ℝ, Fin (D.mult p)

/-- Planar coordinates of an expanded slot in `D.Slot`. -/
def point (D : LocallyFiniteDiagram) : D.Slot → ℝ × ℝ := fun s ↦ s.1

/-- Definitional unfolding of `D.point`. -/
@[simp, grind =]
lemma point_apply (D : LocallyFiniteDiagram) (s : D.Slot) : D.point s = s.1 := rfl

/-- Every slot point lies in `D.supp`. -/
lemma point_mem_supp (D : LocallyFiniteDiagram) (s : D.Slot) : D.point s ∈ D.supp := Fin.pos s.2

/-- Every slot point lies strictly above the diagonal. -/
lemma point_fst_lt_snd (D : LocallyFiniteDiagram) (s : D.Slot) :
    (D.point s).1 < (D.point s).2 :=
  D.lt_of_mem_supp (D.point_mem_supp s)

/-- Equivalence between slots over $p$ and `Fin (D.mult p)`. -/
def fiberSlotEquiv (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    {s : D.Slot // D.point s = p} ≃ Fin (D.mult p) where
  toFun s := s.property ▸ s.val.2
  invFun k := ⟨⟨p, k⟩, rfl⟩
  left_inv := fun ⟨⟨q, k⟩, hq⟩ ↦ by subst hq; rfl
  right_inv _ := rfl

/-- Finite instance on the fiber `{s : D.Slot // D.point s = p}`. -/
noncomputable instance instFintypeFiberSlot (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    Fintype {s : D.Slot // D.point s = p} :=
  Fintype.ofEquiv _ (D.fiberSlotEquiv p).symm

/-- The cardinality of `{s : D.Slot // D.point s = p}` equals `D.mult p`. -/
lemma card_fiberSlot (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    Fintype.card {s : D.Slot // D.point s = p} = D.mult p := by
  simpa using Fintype.card_congr (D.fiberSlotEquiv p)

/-- Pointwise addition of persistence diagrams. -/
def add (D₁ D₂ : LocallyFiniteDiagram) : LocallyFiniteDiagram where
  mult p := D₁.mult p + D₂.mult p
  lt_of_mult_pos p h :=
    if h₁ : 0 < D₁.mult p then D₁.lt_of_mult_pos p h₁
    else D₂.lt_of_mult_pos p (by omega)
  finite_pers_gt ε hε :=
    ((D₁.finite_pers_gt ε hε).union (D₂.finite_pers_gt ε hε)).subset fun p ⟨hpers, hpos⟩ ↦
      if h₁ : 0 < D₁.mult p then Or.inl ⟨hpers, h₁⟩
      else Or.inr ⟨hpers, by omega⟩

/-- Natural-number scalar multiplication of persistence diagrams. -/
def nsmul (n : ℕ) (D : LocallyFiniteDiagram) : LocallyFiniteDiagram where
  mult p := n * D.mult p
  lt_of_mult_pos p h := D.lt_of_mult_pos p (Nat.pos_of_mul_pos_left h)
  finite_pers_gt ε hε :=
    (D.finite_pers_gt ε hε).subset fun _ ⟨hpers, hpos⟩ ↦ ⟨hpers, Nat.pos_of_mul_pos_left hpos⟩

/-- Commutative additive monoid instance on `LocallyFiniteDiagram`. -/
instance instAddCommMonoid : AddCommMonoid LocallyFiniteDiagram where
  zero :=
    { mult := fun _ ↦ 0
      lt_of_mult_pos := fun _ h ↦ absurd h (Nat.not_lt_zero _)
      finite_pers_gt := fun _ _ ↦ by simp }
  add := add
  add_assoc D₁ D₂ D₃ := by ext p; exact Nat.add_assoc _ _ _
  zero_add D := by ext p; exact Nat.zero_add _
  add_zero D := by ext p; exact Nat.add_zero _
  nsmul := nsmul
  nsmul_zero D := by ext p; exact Nat.zero_mul _
  nsmul_succ n D := by ext p; change (n + 1) * D.mult p = n * D.mult p + D.mult p; ring
  add_comm D₁ D₂ := by ext p; exact Nat.add_comm _ _

/-- Scalar multiplication of a persistence diagram by $n \in \mathbb{N}$. -/
instance instSMulNat : SMul ℕ LocallyFiniteDiagram where
  smul := nsmul

/-- Multiplicity of the empty diagram is $0$. -/
@[simp, grind =]
lemma zero_mult (p : ℝ × ℝ) : (0 : LocallyFiniteDiagram).mult p = 0 := rfl

/-- Multiplicity of a sum of diagrams is the sum of multiplicities. -/
@[simp, grind =]
lemma add_mult (D₁ D₂ : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    (D₁ + D₂).mult p = D₁.mult p + D₂.mult p := rfl

/-- Multiplicity of `n • D` is `n * D.mult p`. -/
@[simp, grind =]
lemma smul_nat_mult (n : ℕ) (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    (n • D).mult p = n * D.mult p := rfl

/-- The support of the zero diagram is empty. -/
@[simp]
lemma supp_zero : (0 : LocallyFiniteDiagram).supp = ∅ := by ext p; simp

/-- The support of `D₁ + D₂` is the union of supports. -/
@[simp]
lemma supp_add (D₁ D₂ : LocallyFiniteDiagram) : (D₁ + D₂).supp = D₁.supp ∪ D₂.supp := by
  ext p
  simp only [mem_supp_iff, add_mult, Set.mem_union]
  omega

/-- For nonzero $n \in \mathbb{N}$, the support of `n • D` equals `D.supp`. -/
@[simp]
lemma supp_smul_nat {n : ℕ} (hn : n ≠ 0) (D : LocallyFiniteDiagram) : (n • D).supp = D.supp := by
  ext p
  simp only [mem_supp_iff, smul_nat_mult]
  exact ⟨fun h ↦ Nat.pos_of_mul_pos_left h, fun h ↦ Nat.mul_pos (Nat.pos_of_ne_zero hn) h⟩

/-! ### Rectangle counts and uniqueness -/

/-- Persistent Betti rectangle count $\sum_{p \in D,\, p_1 \le r,\, s < p_2} \langle p \rangle_D$
for $r < s$, and $0$ otherwise. -/
noncomputable def rectCount (D : LocallyFiniteDiagram) (r s : ℝ) : ℕ :=
  if hrs : r < s then
    let hfin : {p ∈ D.supp | p.1 ≤ r ∧ s < p.2}.Finite :=
      (D.finite_supp_pers_gt (s - r) (sub_pos.mpr hrs)).subset fun p ⟨hp, h1, h2⟩ ↦
        ⟨hp, by linarith⟩
    ∑ p ∈ hfin.toFinset, D.mult p
  else 0

/-- For `¬ r < s`, `D.rectCount r s = 0`. -/
@[simp]
lemma rectCount_of_not_lt {D : LocallyFiniteDiagram} {r s : ℝ} (h : ¬ r < s) :
    D.rectCount r s = 0 := by
  rw [rectCount, dite_eq_right h]

/-- Evaluation of `D.rectCount r s` as a sum over any finite superset `S : Finset (ℝ × ℝ)`
containing `{p ∈ D.supp | p.1 ≤ r ∧ s < p.2}` when `r < s`. -/
lemma rectCount_eq_sum_of_subset {D : LocallyFiniteDiagram} {r s : ℝ} (hrs : r < s)
    {S : Finset (ℝ × ℝ)} (hS : {p ∈ D.supp | p.1 ≤ r ∧ s < p.2} ⊆ S) :
    D.rectCount r s = ∑ p ∈ S, if p.1 ≤ r ∧ s < p.2 then D.mult p else 0 := by
  rw [rectCount, dite_eq_left hrs]
  set hfin : {p ∈ D.supp | p.1 ≤ r ∧ s < p.2}.Finite :=
    (D.finite_supp_pers_gt (s - r) (sub_pos.mpr hrs)).subset fun p ⟨hp, h1, h2⟩ ↦
      ⟨hp, by linarith⟩
  rw [← Finset.sum_subset (s₁ := hfin.toFinset) (s₂ := S)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p ∈ D.supp ∧ p.1 ≤ r ∧ s < p.2 := hfin.mem_toFinset.mp hp
    rw [ite_eq_left ⟨hp'.2.1, hp'.2.2⟩]
  · intro p hp
    exact hS (hfin.mem_toFinset.mp hp)
  · intro p _ hpnot
    by_cases hcond : p.1 ≤ r ∧ s < p.2
    · by_cases hpos : 0 < D.mult p
      · exact absurd (hfin.mem_toFinset.mpr ⟨hpos, hcond.1, hcond.2⟩) hpnot
      · push Not at hpos
        rw [ite_eq_left hcond]
        omega
    · rw [ite_eq_right hcond]

/-- `rectCount` vanishes on the zero diagram. -/
@[simp]
lemma rectCount_zero (r s : ℝ) : (0 : LocallyFiniteDiagram).rectCount r s = 0 := by
  by_cases hrs : r < s
  · rw [rectCount_eq_sum_of_subset hrs (S := ∅) (by simp)]
    simp
  · exact rectCount_of_not_lt hrs

/-- `rectCount` is additive in the persistence diagram. -/
@[simp]
lemma rectCount_add (D₁ D₂ : LocallyFiniteDiagram) (r s : ℝ) :
    (D₁ + D₂).rectCount r s = D₁.rectCount r s + D₂.rectCount r s := by
  by_cases hrs : r < s
  · classical
    have hfin₁ : {p ∈ D₁.supp | p.1 ≤ r ∧ s < p.2}.Finite :=
      (D₁.finite_supp_pers_gt (s - r) (sub_pos.mpr hrs)).subset fun p ⟨hp, h1, h2⟩ ↦
        ⟨hp, by linarith⟩
    have hfin₂ : {p ∈ D₂.supp | p.1 ≤ r ∧ s < p.2}.Finite :=
      (D₂.finite_supp_pers_gt (s - r) (sub_pos.mpr hrs)).subset fun p ⟨hp, h1, h2⟩ ↦
        ⟨hp, by linarith⟩
    let S : Finset (ℝ × ℝ) := hfin₁.toFinset ∪ hfin₂.toFinset
    have hS₁ : {p ∈ D₁.supp | p.1 ≤ r ∧ s < p.2} ⊆ S := fun p hp ↦
      Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr hp)
    have hS₂ : {p ∈ D₂.supp | p.1 ≤ r ∧ s < p.2} ⊆ S := fun p hp ↦
      Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr hp)
    have hS₁₂ : {p ∈ (D₁ + D₂).supp | p.1 ≤ r ∧ s < p.2} ⊆ S := by
      rintro p ⟨hp, h1, h2⟩
      rw [supp_add, Set.mem_union] at hp
      rcases hp with hp | hp
      · exact hS₁ ⟨hp, h1, h2⟩
      · exact hS₂ ⟨hp, h1, h2⟩
    rw [rectCount_eq_sum_of_subset hrs hS₁₂, rectCount_eq_sum_of_subset hrs hS₁,
      rectCount_eq_sum_of_subset hrs hS₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hcond : p.1 ≤ r ∧ s < p.2 <;> simp [hcond]
  · simp [rectCount_of_not_lt hrs]

/-- `rectCount` commutes with natural-number scalar multiplication. -/
@[simp]
lemma rectCount_smul_nat (n : ℕ) (D : LocallyFiniteDiagram) (r s : ℝ) :
    (n • D).rectCount r s = n * D.rectCount r s := by
  by_cases hrs : r < s
  · have hfin : {p ∈ D.supp | p.1 ≤ r ∧ s < p.2}.Finite :=
      (D.finite_supp_pers_gt (s - r) (sub_pos.mpr hrs)).subset fun p ⟨hp, h1, h2⟩ ↦
        ⟨hp, by linarith⟩
    have hfinN : {p ∈ (n • D).supp | p.1 ≤ r ∧ s < p.2} ⊆ hfin.toFinset := by
      rintro p ⟨hp, h1, h2⟩
      exact hfin.mem_toFinset.mpr ⟨Nat.pos_of_mul_pos_left hp, h1, h2⟩
    rw [rectCount_eq_sum_of_subset hrs hfinN,
      rectCount_eq_sum_of_subset hrs (fun p hp ↦ hfin.mem_toFinset.mpr hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hcond : p.1 ≤ r ∧ s < p.2 <;> simp [hcond]
  · simp [rectCount_of_not_lt hrs]

/-- Monotonicity of `rectCount` in $(r, s)$: increasing $r$ and decreasing $s$ increases the
rectangle count. -/
lemma rectCount_mono (D : LocallyFiniteDiagram) {r₁ r₂ s₁ s₂ : ℝ}
    (hr : r₁ ≤ r₂) (hs : s₂ ≤ s₁) (hrs₂ : r₂ < s₂) :
    D.rectCount r₁ s₁ ≤ D.rectCount r₂ s₂ := by
  have hrs₁ : r₁ < s₁ := lt_of_le_of_lt hr (lt_of_lt_of_le hrs₂ hs)
  have hfin₂ : {p ∈ D.supp | p.1 ≤ r₂ ∧ s₂ < p.2}.Finite :=
    (D.finite_supp_pers_gt (s₂ - r₂) (sub_pos.mpr hrs₂)).subset fun p ⟨hp, h1, h2⟩ ↦
      ⟨hp, by linarith⟩
  have hsub₁ : {p ∈ D.supp | p.1 ≤ r₁ ∧ s₁ < p.2} ⊆ hfin₂.toFinset := by
    rintro p ⟨hp, h1, h2⟩
    exact hfin₂.mem_toFinset.mpr ⟨hp, h1.trans hr, lt_of_le_of_lt hs h2⟩
  rw [rectCount_eq_sum_of_subset hrs₁ hsub₁,
    rectCount_eq_sum_of_subset hrs₂ (fun p hp ↦ hfin₂.mem_toFinset.mpr hp)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases h1 : p.1 ≤ r₁ ∧ s₁ < p.2
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1.trans hr, lt_of_le_of_lt hs h1.2⟩]
  · rw [ite_eq_right h1]
    exact Nat.zero_le _

/-- Right-continuity of `rectCount` along diagonal shifts $(r + \varepsilon_n, s + \varepsilon_n)$
with $\varepsilon_n > 0$ and $\varepsilon_n \to 0$. -/
lemma tendsto_rectCount_add_right (D : LocallyFiniteDiagram) {r s : ℝ} (hrs : r < s)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, D.rectCount (r + ε n) (s + ε n) = D.rectCount r s := by
  classical
  have hδ : 0 < (s - r) / 2 := by linarith
  have hfin : {p ∈ D.supp | (s - r) / 2 < p.2 - p.1}.Finite := D.finite_supp_pers_gt _ hδ
  let S : Finset (ℝ × ℝ) := hfin.toFinset
  have hev_small : ∀ᶠ n in Filter.atTop, ε n < (s - r) / 2 :=
    (tendsto_order.mp hε_lim).2 ((s - r) / 2) hδ
  have hev_pt : ∀ p ∈ S, ∀ᶠ n in Filter.atTop,
      ((p.1 ≤ r + ε n ∧ s + ε n < p.2) ↔ (p.1 ≤ r ∧ s < p.2)) := by
    intro p _
    by_cases h1 : p.1 ≤ r
    · by_cases h2 : s < p.2
      · filter_upwards [(tendsto_order.mp hε_lim).2 (p.2 - s) (sub_pos.mpr h2)] with n hn
        exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ ⟨by linarith [hε_pos n], by linarith⟩⟩
      · push Not at h2
        filter_upwards with n
        exact ⟨fun h ↦ absurd h.2 (by linarith [hε_pos n]), fun h ↦ absurd h.2 (by linarith)⟩
    · push Not at h1
      filter_upwards [(tendsto_order.mp hε_lim).2 (p.1 - r) (sub_pos.mpr h1)] with n hn
      exact ⟨fun h ↦ absurd h.1 (by linarith), fun h ↦ absurd h.1 (by linarith)⟩
  have hev_all : ∀ᶠ n in Filter.atTop, ∀ p ∈ S,
      ((p.1 ≤ r + ε n ∧ s + ε n < p.2) ↔ (p.1 ≤ r ∧ s < p.2)) :=
    (Filter.eventually_all_finset S).mpr hev_pt
  filter_upwards [hev_small, hev_all] with n hn_small hn_all
  have hrs_n : r + ε n < s + ε n := by linarith
  have hsub_n : {p ∈ D.supp | p.1 ≤ r + ε n ∧ s + ε n < p.2} ⊆ S := by
    rintro p ⟨hp, h1, h2⟩
    exact hfin.mem_toFinset.mpr ⟨hp, by linarith⟩
  have hsub_0 : {p ∈ D.supp | p.1 ≤ r ∧ s < p.2} ⊆ S := by
    rintro p ⟨hp, h1, h2⟩
    exact hfin.mem_toFinset.mpr ⟨hp, by linarith⟩
  rw [rectCount_eq_sum_of_subset hrs_n hsub_n, rectCount_eq_sum_of_subset hrs hsub_0]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hcond : p.1 ≤ r ∧ s < p.2
  · rw [ite_eq_left ((hn_all p hp).mpr hcond), ite_eq_left hcond]
  · rw [ite_eq_right (fun h ↦ hcond ((hn_all p hp).mp h)), ite_eq_right hcond]

end LocallyFiniteDiagram

/-- **Uniqueness from rectangle counts**: two persistence diagrams with identical rectangle
counts on all open-closed strips $(-\infty, r] \times (s, \infty)$ ($r < s$) are equal. -/
theorem eq_of_rectCount_eq {D₁ D₂ : LocallyFiniteDiagram}
    (h : ∀ r s : ℝ, r < s → D₁.rectCount r s = D₂.rectCount r s) : D₁ = D₂ := by
  classical
  ext p
  by_cases hp : p.1 < p.2
  · have hδ₀ : 0 < (p.2 - p.1) / 4 := by linarith
    have hfin₁ : {q ∈ D₁.supp | (p.2 - p.1) / 4 < q.2 - q.1}.Finite :=
      D₁.finite_supp_pers_gt _ hδ₀
    have hfin₂ : {q ∈ D₂.supp | (p.2 - p.1) / 4 < q.2 - q.1}.Finite :=
      D₂.finite_supp_pers_gt _ hδ₀
    let S : Finset (ℝ × ℝ) := insert p (hfin₁.toFinset ∪ hfin₂.toFinset)
    let gaps : Finset ℝ :=
      (S.biUnion fun q ↦
        (if q.1 ≠ p.1 then {|q.1 - p.1|} else ∅) ∪
        (if q.2 ≠ p.2 then {|q.2 - p.2|} else ∅)) ∪ {(p.2 - p.1) / 8}
    have hgaps_ne : gaps.Nonempty := ⟨(p.2 - p.1) / 8, by simp [gaps]⟩
    let ε : ℝ := gaps.inf' hgaps_ne (fun x ↦ x)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at hg
      rcases hg with ⟨q, _, hq | hq⟩ | rfl
      · split_ifs at hq with hne
        · simp only [Finset.mem_singleton] at hq
          subst hq
          exact abs_pos.mpr (sub_ne_zero.mpr hne)
        · simp at hq
      · split_ifs at hq with hne
        · simp only [Finset.mem_singleton] at hq
          subst hq
          exact abs_pos.mpr (sub_ne_zero.mpr hne)
        · simp at hq
      · linarith
    have hε_le_eighth : ε ≤ (p.2 - p.1) / 8 :=
      Finset.inf'_le (fun x ↦ x) (by simp [gaps])
    have hε_le_fst : ∀ q ∈ S, q.1 ≠ p.1 → ε ≤ |q.1 - p.1| := by
      intro q hq hne
      refine Finset.inf'_le (fun x ↦ x) ?_
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
      exact Or.inl ⟨q, hq, Or.inl (by rw [ite_eq_left hne]; exact Finset.mem_singleton_self _)⟩
    have hε_le_snd : ∀ q ∈ S, q.2 ≠ p.2 → ε ≤ |q.2 - p.2| := by
      intro q hq hne
      refine Finset.inf'_le (fun x ↦ x) ?_
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
      exact Or.inl ⟨q, hq, Or.inr (by rw [ite_eq_left hne]; exact Finset.mem_singleton_self _)⟩
    let r₁ : ℝ := p.1 - ε / 2
    let r₂ : ℝ := p.1
    let s₁ : ℝ := p.2 - ε / 2
    let s₂ : ℝ := p.2
    have hr₁s₁ : r₁ < s₁ := by dsimp [r₁, s₁]; linarith
    have hr₂s₁ : r₂ < s₁ := by dsimp [r₂, s₁]; linarith
    have hr₁s₂ : r₁ < s₂ := by dsimp [r₁, s₂]; linarith
    have hr₂s₂ : r₂ < s₂ := hp
    have hsub₁ : ∀ r' s', r' ≤ r₂ → s₁ ≤ s' → {q ∈ D₁.supp | q.1 ≤ r' ∧ s' < q.2} ⊆ S := by
      rintro r' s' hr' hs' q ⟨hq, h1, h2⟩
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr ⟨hq, ?_⟩))
      dsimp [r₂, s₁] at hr' hs'
      linarith
    have hsub₂ : ∀ r' s', r' ≤ r₂ → s₁ ≤ s' → {q ∈ D₂.supp | q.1 ≤ r' ∧ s' < q.2} ⊆ S := by
      rintro r' s' hr' hs' q ⟨hq, h1, h2⟩
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr ⟨hq, ?_⟩))
      dsimp [r₂, s₁] at hr' hs'
      linarith
    have hformula : ∀ (D : LocallyFiniteDiagram),
        (∀ r' s', r' ≤ r₂ → s₁ ≤ s' → {q ∈ D.supp | q.1 ≤ r' ∧ s' < q.2} ⊆ S) →
        (D.rectCount r₂ s₁ : ℤ) - D.rectCount r₁ s₁ - D.rectCount r₂ s₂ + D.rectCount r₁ s₂ =
          D.mult p := by
      intro D hsub
      rw [D.rectCount_eq_sum_of_subset hr₂s₁ (hsub r₂ s₁ le_rfl le_rfl),
        D.rectCount_eq_sum_of_subset hr₁s₁ (hsub r₁ s₁ (by dsimp [r₁, r₂]; linarith) le_rfl),
        D.rectCount_eq_sum_of_subset hr₂s₂ (hsub r₂ s₂ le_rfl (by dsimp [s₁, s₂]; linarith)),
        D.rectCount_eq_sum_of_subset hr₁s₂
          (hsub r₁ s₂ (by dsimp [r₁, r₂]; linarith) (by dsimp [s₁, s₂]; linarith))]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      have hsum :
          ∑ q ∈ S,
            (((if q.1 ≤ r₂ ∧ s₁ < q.2 then (D.mult q : ℤ) else 0) -
              (if q.1 ≤ r₁ ∧ s₁ < q.2 then (D.mult q : ℤ) else 0)) -
              (if q.1 ≤ r₂ ∧ s₂ < q.2 then (D.mult q : ℤ) else 0) +
              (if q.1 ≤ r₁ ∧ s₂ < q.2 then (D.mult q : ℤ) else 0)) =
            ∑ q ∈ S, if q = p then (D.mult p : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        by_cases hqp : q = p
        · subst hqp
          have ha₂ : q.1 ≤ r₂ := le_rfl
          have ha₁ : ¬ q.1 ≤ r₁ := by dsimp [r₁]; linarith
          have hb₁ : s₁ < q.2 := by dsimp [s₁]; linarith
          have hb₂ : ¬ s₂ < q.2 := lt_irrefl _
          simp [ha₂, ha₁, hb₁, hb₂]
        · rw [ite_eq_right hqp]
          by_cases h1 : q.1 = p.1
          · have h2 : q.2 ≠ p.2 := fun h2 ↦ hqp (Prod.ext h1 h2)
            have hgap := hε_le_snd q hq h2
            rcases lt_or_gt_of_ne h2 with hlt | hgt
            · have hb₁ : ¬ s₁ < q.2 := by
                have habs : |q.2 - p.2| = -(q.2 - p.2) := abs_of_neg (sub_neg.mpr hlt)
                dsimp [s₁]; linarith
              have hb₂ : ¬ s₂ < q.2 := by dsimp [s₂]; linarith
              simp [hb₁, hb₂]
            · have hb₁ : s₁ < q.2 := by
                have habs : |q.2 - p.2| = q.2 - p.2 := abs_of_pos (sub_pos.mpr hgt)
                dsimp [s₁]; linarith
              have hb₂ : s₂ < q.2 := by dsimp [s₂]; linarith
              simp [hb₁, hb₂]
          · have hgap := hε_le_fst q hq h1
            rcases lt_or_gt_of_ne h1 with hlt | hgt
            · have ha₁ : q.1 ≤ r₁ := by
                have habs : |q.1 - p.1| = -(q.1 - p.1) := abs_of_neg (sub_neg.mpr hlt)
                dsimp [r₁]; linarith
              have ha₂ : q.1 ≤ r₂ := by dsimp [r₂]; linarith
              simp [ha₁, ha₂]
            · have ha₁ : ¬ q.1 ≤ r₁ := by
                have habs : |q.1 - p.1| = q.1 - p.1 := abs_of_pos (sub_pos.mpr hgt)
                dsimp [r₁]; linarith
              have ha₂ : ¬ q.1 ≤ r₂ := by dsimp [r₂]; linarith
              simp [ha₁, ha₂]
      calc
        ((∑ q ∈ S, (if q.1 ≤ r₂ ∧ s₁ < q.2 then (D.mult q : ℤ) else 0)) -
            ∑ q ∈ S, (if q.1 ≤ r₁ ∧ s₁ < q.2 then (D.mult q : ℤ) else 0)) -
            (∑ q ∈ S, (if q.1 ≤ r₂ ∧ s₂ < q.2 then (D.mult q : ℤ) else 0)) +
            ∑ q ∈ S, (if q.1 ≤ r₁ ∧ s₂ < q.2 then (D.mult q : ℤ) else 0)
          = ∑ q ∈ S,
              (((if q.1 ≤ r₂ ∧ s₁ < q.2 then (D.mult q : ℤ) else 0) -
                (if q.1 ≤ r₁ ∧ s₁ < q.2 then (D.mult q : ℤ) else 0)) -
                (if q.1 ≤ r₂ ∧ s₂ < q.2 then (D.mult q : ℤ) else 0) +
                (if q.1 ≤ r₁ ∧ s₂ < q.2 then (D.mult q : ℤ) else 0)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = ∑ q ∈ S, if q = p then (D.mult p : ℤ) else 0 := hsum
        _ = (D.mult p : ℤ) := by simp [S]
    have h₁ := hformula D₁ hsub₁
    have h₂ := hformula D₂ hsub₂
    rw [h r₂ s₁ hr₂s₁, h r₁ s₁ hr₁s₁, h r₂ s₂ hr₂s₂, h r₁ s₂ hr₁s₂] at h₁
    exact Nat.cast_injective (h₁.symm.trans h₂)
  · have hm₁ : D₁.mult p = 0 := by
      by_contra hne
      exact hp (D₁.lt_of_mult_pos p (Nat.pos_of_ne_zero hne))
    have hm₂ : D₂.mult p = 0 := by
      by_contra hne
      exact hp (D₂.lt_of_mult_pos p (Nat.pos_of_ne_zero hne))
    exact hm₁.trans hm₂.symm

/-! ### Bottleneck matching, limit closure, separation lower bound, and Cauchy completeness -/

/-- Diagonal-padded planar $L^\infty$ bottleneck $\delta$-matching between two persistence
diagrams $D_1$ and $D_2$ via their expanded slot families. -/
def IsBottleneckMatched (D₁ D₂ : LocallyFiniteDiagram) (δ : ℝ) : Prop :=
  IsDiagBottleneckMatched D₁.point D₂.point δ

/-- Dot-notation alias for `AlgebraicTopology.IsBottleneckMatched`. -/
abbrev LocallyFiniteDiagram.IsBottleneckMatched := AlgebraicTopology.IsBottleneckMatched

/-- Unfolding characterization of `IsBottleneckMatched`. -/
@[grind =]
lemma isBottleneckMatched_iff (D₁ D₂ : LocallyFiniteDiagram) (δ : ℝ) :
    IsBottleneckMatched D₁ D₂ δ ↔ IsDiagBottleneckMatched D₁.point D₂.point δ := Iff.rfl

/-- Nonnegativity of any bottleneck matching threshold between persistence diagrams. -/
lemma IsBottleneckMatched.nonneg {D₁ D₂ : LocallyFiniteDiagram} {δ : ℝ}
    (h : IsBottleneckMatched D₁ D₂ δ) : 0 ≤ δ := h.1

/-- Reflexivity of `IsBottleneckMatched` at threshold $0$. -/
lemma IsBottleneckMatched.refl (D : LocallyFiniteDiagram) : IsBottleneckMatched D D 0 :=
  IsDiagBottleneckMatched.refl D.point

/-- Symmetry of `IsBottleneckMatched`. -/
lemma IsBottleneckMatched.symm {D₁ D₂ : LocallyFiniteDiagram} {δ : ℝ}
    (h : IsBottleneckMatched D₁ D₂ δ) : IsBottleneckMatched D₂ D₁ δ :=
  IsDiagBottleneckMatched.symm h

/-- Triangle inequality for `IsBottleneckMatched`. -/
theorem IsBottleneckMatched.trans {D₁ D₂ D₃ : LocallyFiniteDiagram} {δ₁ δ₂ : ℝ}
    (h₁₂ : IsBottleneckMatched D₁ D₂ δ₁) (h₂₃ : IsBottleneckMatched D₂ D₃ δ₂) :
    IsBottleneckMatched D₁ D₃ (δ₁ + δ₂) :=
  IsDiagBottleneckMatched.trans h₁₂ h₂₃

/-- Threshold monotonicity of `IsBottleneckMatched`. -/
lemma IsBottleneckMatched.mono {D₁ D₂ : LocallyFiniteDiagram} {δ₁ δ₂ : ℝ}
    (h : IsBottleneckMatched D₁ D₂ δ₁) (hδ : δ₁ ≤ δ₂) : IsBottleneckMatched D₁ D₂ δ₂ :=
  IsDiagBottleneckMatched.mono h hδ

/-- Monotonicity of rectangle counts under a bottleneck $\delta$-matching: when
$r + 2\delta < s$, `D₁.rectCount r s ≤ D₂.rectCount (r + δ) (s - δ)`. -/
theorem rectCount_le_of_isBottleneckMatched {D₁ D₂ : LocallyFiniteDiagram} {δ r s : ℝ}
    (hm : IsBottleneckMatched D₁ D₂ δ) (hrs : r + 2 * δ < s) :
    D₁.rectCount r s ≤ D₂.rectCount (r + δ) (s - δ) := by
  classical
  rcases hm with ⟨hδ, m, hpair, hleft, _⟩
  have hrs₁ : r < s := by linarith
  have hrs₂ : r + δ < s - δ := by linarith
  have hfin₁ : {p ∈ D₁.supp | p.1 ≤ r ∧ s < p.2}.Finite :=
    (D₁.finite_supp_pers_gt (s - r) (sub_pos.mpr hrs₁)).subset fun p ⟨hp, h1, h2⟩ ↦
      ⟨hp, by linarith⟩
  have hfin₂ : {p ∈ D₂.supp | p.1 ≤ r + δ ∧ s - δ < p.2}.Finite :=
    (D₂.finite_supp_pers_gt ((s - δ) - (r + δ)) (sub_pos.mpr hrs₂)).subset fun p ⟨hp, h1, h2⟩ ↦
      ⟨hp, by linarith⟩
  let A := {u : D₁.Slot // (D₁.point u).1 ≤ r ∧ s < (D₁.point u).2}
  let B := {v : D₂.Slot // (D₂.point v).1 ≤ r + δ ∧ s - δ < (D₂.point v).2}
  let eA : A ≃ Σ p : hfin₁.toFinset, Fin (D₁.mult p.val) :=
    { toFun := fun u ↦ ⟨⟨u.val.1, hfin₁.mem_toFinset.mpr ⟨Fin.pos u.val.2, u.property.1,
      u.property.2⟩⟩, u.val.2⟩
      invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, (hfin₁.mem_toFinset.mp x.1.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eB : B ≃ Σ p : hfin₂.toFinset, Fin (D₂.mult p.val) :=
    { toFun := fun v ↦ ⟨⟨v.val.1, hfin₂.mem_toFinset.mpr ⟨Fin.pos v.val.2, v.property.1,
      v.property.2⟩⟩, v.val.2⟩
      invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, (hfin₂.mem_toFinset.mp x.1.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcardA : Nat.card A = D₁.rectCount r s := by
    rw [Nat.card_congr eA, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_coe_sort]
    rw [D₁.rectCount_eq_sum_of_subset hrs₁ (fun p hp ↦ hfin₁.mem_toFinset.mpr hp)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := hfin₁.mem_toFinset.mp hp
    rw [ite_eq_left ⟨hp'.2.1, hp'.2.2⟩]
  have hcardB : Nat.card B = D₂.rectCount (r + δ) (s - δ) := by
    rw [Nat.card_congr eB, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_coe_sort]
    rw [D₂.rectCount_eq_sum_of_subset hrs₂ (fun p hp ↦ hfin₂.mem_toFinset.mpr hp)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := hfin₂.mem_toFinset.mp hp
    rw [ite_eq_left ⟨hp'.2.1, hp'.2.2⟩]
  have hmap : ∀ u : A, ∃ v : B, m u.val = some v.val := by
    intro u
    rcases hmu : m u.val with _ | v
    · have hdiag := hleft u.val hmu
      rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr (D₁.point_fst_lt_snd u.val))] at hdiag
      linarith [u.property.1, u.property.2]
    · have hd := hpair u.val v hmu
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have hd1 : |(D₁.point u.val).1 - (D₂.point v).1| ≤ δ := (le_max_left _ _).trans hd
      have hd2 : |(D₁.point u.val).2 - (D₂.point v).2| ≤ δ := (le_max_right _ _).trans hd
      rw [abs_le] at hd1 hd2
      exact ⟨⟨v, by linarith [u.property.1], by linarith [u.property.2]⟩, rfl⟩
  choose f hf using hmap
  have hinj : Function.Injective f := by
    intro u₁ u₂ heq
    apply Subtype.ext
    have h1 : m.symm (f u₂).val = some u₁.val :=
      (m.eq_some_iff (a := u₁.val) (b := (f u₂).val)).mpr (by rw [hf u₁, heq])
    have h2 : m.symm (f u₂).val = some u₂.val :=
      (m.eq_some_iff (a := u₂.val) (b := (f u₂).val)).mpr (hf u₂)
    exact Option.some.inj (h1.symm.trans h2)
  let instFA : Fintype A := Fintype.ofEquiv _ eA.symm
  let instFB : Fintype B := Fintype.ofEquiv _ eB.symm
  rw [← hcardA, ← hcardB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact @Fintype.card_le_of_injective A B instFA instFB f hinj

private lemma le_of_frequently_le_of_tendsto {a b : ℕ → ℝ} {aLim bLim : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds aLim))
    (hb : Filter.Tendsto b Filter.atTop (nhds bLim))
    (hfreq : ∃ᶠ k in Filter.atTop, a k ≤ b k) : aLim ≤ bLim := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ k in Filter.atTop, b k < a k := by
    filter_upwards [(tendsto_order.mp ha).left ((aLim + bLim) / 2) (by linarith),
      (tendsto_order.mp hb).right ((aLim + bLim) / 2) (by linarith)] with k hka hkb
    linarith
  rcases (hfreq.and_eventually hev).exists with ⟨k, hle, hlt'⟩
  linarith

/-- Limit closure of `IsDiagBottleneckMatched` on finite index types: if finite planar
diagrams $D_1^{(k)}, D_2^{(k)}$ converge pointwise to $D_1^\infty, D_2^\infty$ and
$\delta_k \to \delta_\infty$ with `IsDiagBottleneckMatched (D₁ k) (D₂ k) (δ k)`, then
`IsDiagBottleneckMatched D₁Lim D₂Lim δLim`. -/
theorem isDiagBottleneckMatched_of_tendsto {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {D₁ : ℕ → ι₁ → ℝ × ℝ} {D₂ : ℕ → ι₂ → ℝ × ℝ} {D₁Lim : ι₁ → ℝ × ℝ} {D₂Lim : ι₂ → ℝ × ℝ}
    {δ : ℕ → ℝ} {δLim : ℝ}
    (hD₁ : ∀ i, Filter.Tendsto (fun k ↦ D₁ k i) Filter.atTop (nhds (D₁Lim i)))
    (hD₂ : ∀ j, Filter.Tendsto (fun k ↦ D₂ k j) Filter.atTop (nhds (D₂Lim j)))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds δLim))
    (hm : ∀ k, IsDiagBottleneckMatched (D₁ k) (D₂ k) (δ k)) :
    IsDiagBottleneckMatched D₁Lim D₂Lim δLim := by
  let instF₁ : Fintype ι₁ := Fintype.ofFinite ι₁
  let instF₂ : Fintype ι₂ := Fintype.ofFinite ι₂
  have hfin : Finite (ι₁ ≃. ι₂) := @Fintype.finite _ (@PEquiv.instFintype ι₁ ι₂ instF₁ instF₂)
  choose m hm_pair hm_left hm_right using fun k ↦ (hm k).2
  obtain ⟨m₀, hm₀⟩ := @Finite.exists_infinite_fiber ℕ (ι₁ ≃. ι₂) inferInstance hfin m
  have hfreq : ∃ᶠ k in Filter.atTop, m k = m₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hm₀)
  refine ⟨ge_of_tendsto hδ (Filter.Eventually.of_forall fun k ↦ (hm k).1), m₀, ?_, ?_, ?_⟩
  · intro i j hij
    have hdist : Filter.Tendsto (fun k ↦ dist (D₁ k i) (D₂ k j)) Filter.atTop
        (nhds (dist (D₁Lim i) (D₂Lim j))) :=
      (continuous_dist.tendsto (D₁Lim i, D₂Lim j)).comp ((hD₁ i).prodMk_nhds (hD₂ j))
    exact le_of_frequently_le_of_tendsto hdist hδ (hfreq.mono fun k hk ↦ hm_pair k i j (hk ▸ hij))
  · intro i hi
    have hdiag : Filter.Tendsto (fun k ↦ diagonalProj (D₁ k i)) Filter.atTop
        (nhds (diagonalProj (D₁Lim i))) :=
      (continuous_diagonalProj.tendsto (D₁Lim i)).comp (hD₁ i)
    have hdist : Filter.Tendsto (fun k ↦ dist (D₁ k i) (diagonalProj (D₁ k i))) Filter.atTop
        (nhds (dist (D₁Lim i) (diagonalProj (D₁Lim i)))) :=
      (continuous_dist.tendsto (D₁Lim i, diagonalProj (D₁Lim i))).comp ((hD₁ i).prodMk_nhds hdiag)
    exact le_of_frequently_le_of_tendsto hdist hδ (hfreq.mono fun k hk ↦ hm_left k i (hk ▸ hi))
  · intro j hj
    have hdiag : Filter.Tendsto (fun k ↦ diagonalProj (D₂ k j)) Filter.atTop
        (nhds (diagonalProj (D₂Lim j))) :=
      (continuous_diagonalProj.tendsto (D₂Lim j)).comp (hD₂ j)
    have hdist : Filter.Tendsto (fun k ↦ dist (D₂ k j) (diagonalProj (D₂ k j))) Filter.atTop
        (nhds (dist (D₂Lim j) (diagonalProj (D₂Lim j)))) :=
      (continuous_dist.tendsto (D₂Lim j, diagonalProj (D₂Lim j))).comp ((hD₂ j).prodMk_nhds hdiag)
    exact le_of_frequently_le_of_tendsto hdist hδ (hfreq.mono fun k hk ↦ hm_right k j (hk ▸ hj))

private lemma eq_of_isBottleneckMatched_inv_nat (D₁ D₂ : LocallyFiniteDiagram)
    (hm : ∀ n : ℕ, IsBottleneckMatched D₁ D₂ (1 / ((n : ℝ) + 1))) : D₁ = D₂ := by
  classical
  ext p
  by_cases hp : p.1 < p.2
  · have hpers : 0 < (p.2 - p.1) / 2 := by linarith
    have hfin₁ := D₁.finite_supp_pers_gt ((p.2 - p.1) / 2) hpers
    have hfin₂ := D₂.finite_supp_pers_gt ((p.2 - p.1) / 2) hpers
    let S : Finset (ℝ × ℝ) := hfin₁.toFinset ∪ hfin₂.toFinset
    let gaps : Finset ℝ :=
      (S.biUnion fun q ↦ if q ≠ p then {dist p q} else ∅) ∪ {(p.2 - p.1) / 4}
    have hgaps_ne : gaps.Nonempty := ⟨(p.2 - p.1) / 4, by simp [gaps]⟩
    let r : ℝ := gaps.inf' hgaps_ne (fun x ↦ x)
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at hg
      rcases hg with ⟨q, _, hq⟩ | rfl
      · split_ifs at hq with hne
        · simp only [Finset.mem_singleton] at hq
          subst hq
          exact dist_pos.mpr hne.symm
        · simp at hq
      · linarith
    have hr_le_quarter : r ≤ (p.2 - p.1) / 4 := Finset.inf'_le (fun x ↦ x) (by simp [gaps])
    have hr_le_dist : ∀ q ∈ S, q ≠ p → r ≤ dist p q := by
      intro q hq hne
      refine Finset.inf'_le (fun x ↦ x) ?_
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
      exact Or.inl ⟨q, hq, by rw [ite_eq_left hne]; exact Finset.mem_singleton_self _⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr_pos).mp hn
      nlinarith
    rcases hm n with ⟨_, m, hpair, hleft, hright⟩
    have hfwd : ∀ s : {s : D₁.Slot // D₁.point s = p},
        ∃ t : {t : D₂.Slot // D₂.point t = p}, m s.val = some t.val := by
      rintro ⟨s, hs⟩
      rcases hms : m s with _ | t
      · have hdiag := hleft s hms
        rw [hs, dist_diagonalProj, abs_of_pos (sub_pos.mpr hp)] at hdiag
        linarith
      · have hd := hpair s t hms
        rw [hs] at hd
        have hd_lt : dist p (D₂.point t) < r := hd.trans_lt hinv_lt
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
        have hd1 : |p.1 - (D₂.point t).1| ≤ 1 / ((n : ℝ) + 1) := (le_max_left _ _).trans hd
        have hd2 : |p.2 - (D₂.point t).2| ≤ 1 / ((n : ℝ) + 1) := (le_max_right _ _).trans hd
        rw [abs_le] at hd1 hd2
        have ht_mem : D₂.point t ∈ S :=
          Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr ⟨Fin.pos t.2, by linarith⟩)
        have htp : D₂.point t = p := by
          by_contra hne
          exact not_le_of_gt hd_lt (hr_le_dist (D₂.point t) ht_mem hne)
        exact ⟨⟨t, htp⟩, rfl⟩
    have hbwd : ∀ t : {t : D₂.Slot // D₂.point t = p},
        ∃ s : {s : D₁.Slot // D₁.point s = p}, m.symm t.val = some s.val := by
      rintro ⟨t, ht⟩
      rcases hmt : m.symm t with _ | s
      · have hdiag := hright t hmt
        rw [ht, dist_diagonalProj, abs_of_pos (sub_pos.mpr hp)] at hdiag
        linarith
      · have hd := hpair s t ((m.eq_some_iff).mp hmt)
        rw [ht] at hd
        have hd_lt : dist (D₁.point s) p < r := hd.trans_lt hinv_lt
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
        have hd1 : |(D₁.point s).1 - p.1| ≤ 1 / ((n : ℝ) + 1) := (le_max_left _ _).trans hd
        have hd2 : |(D₁.point s).2 - p.2| ≤ 1 / ((n : ℝ) + 1) := (le_max_right _ _).trans hd
        rw [abs_le] at hd1 hd2
        have hs_mem : D₁.point s ∈ S :=
          Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr ⟨Fin.pos s.2, by linarith⟩)
        have hsp : D₁.point s = p := by
          by_contra hne
          exact not_le_of_gt (dist_comm (D₁.point s) p ▸ hd_lt)
            (hr_le_dist (D₁.point s) hs_mem hne)
        exact ⟨⟨s, hsp⟩, rfl⟩
    choose f hf using hfwd
    choose g hg using hbwd
    have heq : Fintype.card {s : D₁.Slot // D₁.point s = p} =
        Fintype.card {t : D₂.Slot // D₂.point t = p} :=
      Fintype.card_congr
        { toFun := f
          invFun := g
          left_inv := fun s ↦ Subtype.ext (Option.some.inj ((hg (f s)).symm.trans
            ((m.eq_some_iff (a := s.val) (b := (f s).val)).mpr (hf s))))
          right_inv := fun t ↦ Subtype.ext (Option.some.inj ((hf (g t)).symm.trans
            ((m.eq_some_iff (a := (g t).val) (b := t.val)).mp (hg t)))) }
    simpa only [D₁.card_fiberSlot p, D₂.card_fiberSlot p] using heq
  · have hm₁ : D₁.mult p = 0 := by
      by_contra hne
      exact hp (D₁.lt_of_mult_pos p (Nat.pos_of_ne_zero hne))
    have hm₂ : D₂.mult p = 0 := by
      by_contra hne
      exact hp (D₂.lt_of_mult_pos p (Nat.pos_of_ne_zero hne))
    exact hm₁.trans hm₂.symm

/-- **Limit matching closure**: if two persistence diagrams are bottleneck matched at thresholds
$\delta + 1 / (n + 1)$ for all $n \in \mathbb{N}$ (with $\delta \ge 0$), then they are bottleneck
matched at threshold $\delta$. -/
theorem isBottleneckMatched_of_tendsto (D₁ D₂ : LocallyFiniteDiagram) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ n : ℕ, IsBottleneckMatched D₁ D₂ (δ + 1 / ((n : ℝ) + 1))) :
    IsBottleneckMatched D₁ D₂ δ := by
  classical
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hm' : ∀ n : ℕ, IsBottleneckMatched D₁ D₂ (1 / ((n : ℝ) + 1)) := fun n ↦ by
      simpa using hm n
    rw [eq_of_isBottleneckMatched_inv_nat D₁ D₂ hm']
    exact IsBottleneckMatched.refl D₂
  · have hfinS₁ := D₁.finite_supp_dist_diagonalProj_gt δ hδ_pos
    have hfinS₂ := D₂.finite_supp_dist_diagonalProj_gt δ hδ_pos
    let A₁ := {s : D₁.Slot // δ < dist (D₁.point s) (diagonalProj (D₁.point s))}
    let A₂ := {t : D₂.Slot // δ < dist (D₂.point t) (diagonalProj (D₂.point t))}
    let eA₁ : A₁ ≃ Σ p : hfinS₁.toFinset, Fin (D₁.mult p.val) :=
      { toFun := fun s ↦ ⟨⟨s.val.1, hfinS₁.mem_toFinset.mpr ⟨Fin.pos s.val.2, s.property⟩⟩, s.val.2⟩
        invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, (hfinS₁.mem_toFinset.mp x.1.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eA₂ : A₂ ≃ Σ p : hfinS₂.toFinset, Fin (D₂.mult p.val) :=
      { toFun := fun t ↦ ⟨⟨t.val.1, hfinS₂.mem_toFinset.mpr ⟨Fin.pos t.val.2, t.property⟩⟩, t.val.2⟩
        invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, (hfinS₂.mem_toFinset.mp x.1.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let instFA₁ : Fintype A₁ := Fintype.ofEquiv _ eA₁.symm
    let instFA₂ : Fintype A₂ := Fintype.ofEquiv _ eA₂.symm
    let gaps : Finset ℝ :=
      ((@Finset.univ A₁ instFA₁).image
          (fun s ↦ dist (D₁.point s.val) (diagonalProj (D₁.point s.val)) - δ)) ∪
        ((@Finset.univ A₂ instFA₂).image
          (fun t ↦ dist (D₂.point t.val) (diagonalProj (D₂.point t.val)) - δ)) ∪ {δ}
    have hgaps_ne : gaps.Nonempty := ⟨δ, by simp [gaps]⟩
    let μ : ℝ := gaps.inf' hgaps_ne (fun x ↦ x)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hg
      rcases hg with (⟨s, _, rfl⟩ | ⟨t, _, rfl⟩) | rfl
      · exact sub_pos.mpr s.property
      · exact sub_pos.mpr t.property
      · exact hδ_pos
    have hμ_le_delta : μ ≤ δ := Finset.inf'_le (fun x ↦ x) (by simp [gaps])
    have hμ₁ : ∀ s : D₁.Slot, δ < dist (D₁.point s) (diagonalProj (D₁.point s)) →
        δ + μ ≤ dist (D₁.point s) (diagonalProj (D₁.point s)) := by
      intro s hs
      have hle : μ ≤ dist (D₁.point s) (diagonalProj (D₁.point s)) - δ := by
        refine Finset.inf'_le (fun x ↦ x) ?_
        simp only [gaps, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨⟨s, hs⟩, @Finset.mem_univ A₁ instFA₁ _, rfl⟩)
      linarith
    have hμ₂ : ∀ t : D₂.Slot, δ < dist (D₂.point t) (diagonalProj (D₂.point t)) →
        δ + μ ≤ dist (D₂.point t) (diagonalProj (D₂.point t)) := by
      intro t ht
      have hle : μ ≤ dist (D₂.point t) (diagonalProj (D₂.point t)) - δ := by
        refine Finset.inf'_le (fun x ↦ x) ?_
        simp only [gaps, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨⟨t, ht⟩, @Finset.mem_univ A₂ instFA₂ _, rfl⟩)
      linarith
    let η : ℝ := μ / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hη_lt_δ : η < δ := by dsimp [η]; linarith
    have hfinT₁ := D₁.finite_supp_dist_diagonalProj_gt η hη_pos
    have hfinT₂ := D₂.finite_supp_dist_diagonalProj_gt η hη_pos
    let B₁ := {s : D₁.Slot // η < dist (D₁.point s) (diagonalProj (D₁.point s))}
    let B₂ := {t : D₂.Slot // η < dist (D₂.point t) (diagonalProj (D₂.point t))}
    let eB₁ : B₁ ≃ Σ p : hfinT₁.toFinset, Fin (D₁.mult p.val) :=
      { toFun := fun s ↦ ⟨⟨s.val.1, hfinT₁.mem_toFinset.mpr ⟨Fin.pos s.val.2, s.property⟩⟩, s.val.2⟩
        invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, (hfinT₁.mem_toFinset.mp x.1.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eB₂ : B₂ ≃ Σ p : hfinT₂.toFinset, Fin (D₂.mult p.val) :=
      { toFun := fun t ↦ ⟨⟨t.val.1, hfinT₂.mem_toFinset.mpr ⟨Fin.pos t.val.2, t.property⟩⟩, t.val.2⟩
        invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩, (hfinT₂.mem_toFinset.mp x.1.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let instFB₁ : Fintype B₁ := Fintype.ofEquiv _ eB₁.symm
    let instFB₂ : Fintype B₂ := Fintype.ofEquiv _ eB₂.symm
    let instFPE : Fintype (B₁ ≃. B₂) := @PEquiv.instFintype B₁ B₂ instFB₁ instFB₂
    have hfinPE : Finite (B₁ ≃. B₂) := @Fintype.finite _ instFPE
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    have hinv_N : ∀ k : ℕ, 1 / (((N + k : ℕ) : ℝ) + 1) < η := by
      intro k
      have hk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hk_pos]
      have h1 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN
      push_cast
      nlinarith
    choose m hm_pair hm_left hm_right using fun n ↦ (hm n).2
    let m' : ℕ → B₁ ≃. B₂ := fun k ↦
      { toFun := fun s ↦ (m (N + k) s.val).bind fun t ↦
          if ht : η < dist (D₂.point t) (diagonalProj (D₂.point t)) then some ⟨t, ht⟩ else none
        invFun := fun t ↦ ((m (N + k)).symm t.val).bind fun s ↦
          if hs : η < dist (D₁.point s) (diagonalProj (D₁.point s)) then some ⟨s, hs⟩ else none
        inv := fun s t ↦ by
          constructor
          · intro hb
            cases hbm : (m (N + k)).symm t.val with
            | none => rw [hbm] at hb; cases hb
            | some s' =>
              rw [hbm, Option.bind_some] at hb
              split_ifs at hb with hs'
              simp only [Option.some.injEq] at hb
              have hss' : s' = s.val := congrArg Subtype.val hb
              rw [hss'] at hbm
              have hfm : m (N + k) s.val = some t.val :=
                ((m (N + k)).eq_some_iff (a := s.val) (b := t.val)).mp hbm
              rw [hfm, Option.bind_some, dite_eq_left t.property]
          · intro hf
            cases hfm : m (N + k) s.val with
            | none => rw [hfm] at hf; cases hf
            | some t' =>
              rw [hfm, Option.bind_some] at hf
              split_ifs at hf with ht'
              simp only [Option.some.injEq] at hf
              have htt' : t' = t.val := congrArg Subtype.val hf
              rw [htt'] at hfm
              have hbm : (m (N + k)).symm t.val = some s.val :=
                ((m (N + k)).eq_some_iff (a := s.val) (b := t.val)).mpr hfm
              rw [hbm, Option.bind_some, dite_eq_left s.property] }
    obtain ⟨m'₀, hm'₀⟩ := @Finite.exists_infinite_fiber ℕ (B₁ ≃. B₂) inferInstance hfinPE m'
    have hfreq : ∃ᶠ k in Filter.atTop, m' k = m'₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hm'₀)
    let m₀ : D₁.Slot ≃. D₂.Slot :=
      { toFun := fun s ↦
          if hs : η < dist (D₁.point s) (diagonalProj (D₁.point s)) then
            (m'₀ ⟨s, hs⟩).map Subtype.val
          else none
        invFun := fun t ↦
          if ht : η < dist (D₂.point t) (diagonalProj (D₂.point t)) then
            (m'₀.symm ⟨t, ht⟩).map Subtype.val
          else none
        inv := fun s t ↦ by
          constructor
          · intro hb
            split_ifs at hb with ht
            cases hbm : m'₀.symm ⟨t, ht⟩ with
            | none => rw [hbm] at hb; cases hb
            | some s' =>
              rw [hbm] at hb
              simp only [Option.map_some, Option.some.injEq] at hb
              have hs' : s'.val = s := hb
              have hs : η < dist (D₁.point s) (diagonalProj (D₁.point s)) := hs' ▸ s'.property
              rw [dite_eq_left hs]
              have hsub : (⟨s, hs⟩ : B₁) = s' := Subtype.ext hs'.symm
              rw [hsub, (m'₀.eq_some_iff (a := s') (b := ⟨t, ht⟩)).mp hbm]
              rfl
          · intro hf
            split_ifs at hf with hs
            cases hfm : m'₀ ⟨s, hs⟩ with
            | none => rw [hfm] at hf; cases hf
            | some t' =>
              rw [hfm] at hf
              simp only [Option.map_some, Option.some.injEq] at hf
              have ht' : t'.val = t := hf
              have ht : η < dist (D₂.point t) (diagonalProj (D₂.point t)) := ht' ▸ t'.property
              rw [dite_eq_left ht]
              have hsub : (⟨t, ht⟩ : B₂) = t' := Subtype.ext ht'.symm
              rw [hsub, (m'₀.eq_some_iff (a := ⟨s, hs⟩) (b := t')).mpr hfm]
              rfl }
    refine ⟨hδ, m₀, ?_, ?_, ?_⟩
    · intro s t hst
      change (if hs : η < dist (D₁.point s) (diagonalProj (D₁.point s)) then
        (m'₀ ⟨s, hs⟩).map Subtype.val else none) = some t at hst
      split_ifs at hst with hs
      cases hfm : m'₀ ⟨s, hs⟩ with
      | none => rw [hfm] at hst; cases hst
      | some t' =>
        rw [hfm] at hst
        simp only [Option.map_some, Option.some.injEq] at hst
        have ht' : t'.val = t := hst
        have htend : Filter.Tendsto (fun k : ℕ ↦ δ + 1 / (((N + k : ℕ) : ℝ) + 1))
            Filter.atTop (nhds δ) := by
          rw [tendsto_order]
          refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun k ↦ ?_, fun b hb ↦ ?_⟩
          · have hpos : 0 < 1 / (((N + k : ℕ) : ℝ) + 1) := by positivity
            linarith
          · obtain ⟨K, hK⟩ := exists_nat_gt (1 / (b - δ))
            refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
            have h1 : 1 < (K : ℝ) * (b - δ) := (div_lt_iff₀ (sub_pos.mpr hb)).mp hK
            have hk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by positivity
            have hk_cast : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            have hdiv : 1 / (((N + k : ℕ) : ℝ) + 1) < b - δ := by
              rw [div_lt_iff₀ hk_pos]
              push_cast
              nlinarith
            linarith
        refine le_of_frequently_le_of_tendsto tendsto_const_nhds htend ?_
        refine hfreq.mono fun k hk ↦ ?_
        have hmk : m' k ⟨s, hs⟩ = some t' := by rw [hk, hfm]
        change ((m (N + k) s).bind fun t'' ↦
          if ht'' : η < dist (D₂.point t'') (diagonalProj (D₂.point t'')) then
            some (⟨t'', ht''⟩ : B₂) else none) = some t' at hmk
        cases hm_orig : m (N + k) s with
        | none => rw [hm_orig] at hmk; cases hmk
        | some t'' =>
          rw [hm_orig, Option.bind_some] at hmk
          split_ifs at hmk with ht''
          simp only [Option.some.injEq] at hmk
          have heq : t'' = t := (congrArg Subtype.val hmk).trans ht'
          exact hm_pair (N + k) s t (heq ▸ hm_orig)
    · intro s hs_none
      change (if hs : η < dist (D₁.point s) (diagonalProj (D₁.point s)) then
        (m'₀ ⟨s, hs⟩).map Subtype.val else none) = none at hs_none
      by_cases hs : η < dist (D₁.point s) (diagonalProj (D₁.point s))
      · rw [dite_eq_left hs] at hs_none
        have hm'₀_none : m'₀ ⟨s, hs⟩ = none := by
          cases h : m'₀ ⟨s, hs⟩ with
          | none => rfl
          | some t' => rw [h] at hs_none; cases hs_none
        by_contra hgt
        push Not at hgt
        have hgap := hμ₁ s hgt
        rcases Filter.frequently_atTop.mp hfreq 0 with ⟨k, _, hk⟩
        have hk_lt : 1 / (((N + k : ℕ) : ℝ) + 1) < μ / 2 := hinv_N k
        have hmk : m' k ⟨s, hs⟩ = none := by rw [hk, hm'₀_none]
        change ((m (N + k) s).bind fun t ↦
          if ht : η < dist (D₂.point t) (diagonalProj (D₂.point t)) then
            some (⟨t, ht⟩ : B₂) else none) = none at hmk
        cases hm_orig : m (N + k) s with
        | none =>
          have hdiag := hm_left (N + k) s hm_orig
          linarith
        | some t =>
          rw [hm_orig, Option.bind_some] at hmk
          split_ifs at hmk with ht
          push Not at ht
          have hd := hm_pair (N + k) s t hm_orig
          have htri := dist_triangle (D₁.point s) (D₂.point t) (diagonalProj (D₂.point t))
          have hproj := dist_diagonalProj_le_of_mem_diagonal (D₁.point s)
            (diagonalProj_mem_diagonal (D₂.point t))
          dsimp only [η] at ht
          linarith
      · push Not at hs
        linarith
    · intro t ht_none
      change (if ht : η < dist (D₂.point t) (diagonalProj (D₂.point t)) then
        (m'₀.symm ⟨t, ht⟩).map Subtype.val else none) = none at ht_none
      by_cases ht : η < dist (D₂.point t) (diagonalProj (D₂.point t))
      · rw [dite_eq_left ht] at ht_none
        have hm'₀_none : m'₀.symm ⟨t, ht⟩ = none := by
          cases h : m'₀.symm ⟨t, ht⟩ with
          | none => rfl
          | some s' => rw [h] at ht_none; cases ht_none
        by_contra hgt
        push Not at hgt
        have hgap := hμ₂ t hgt
        rcases Filter.frequently_atTop.mp hfreq 0 with ⟨k, _, hk⟩
        have hk_lt : 1 / (((N + k : ℕ) : ℝ) + 1) < μ / 2 := hinv_N k
        have hmk : (m' k).symm ⟨t, ht⟩ = none := by rw [hk, hm'₀_none]
        change (((m (N + k)).symm t).bind fun s ↦
          if hs : η < dist (D₁.point s) (diagonalProj (D₁.point s)) then
            some (⟨s, hs⟩ : B₁) else none) = none at hmk
        cases hm_orig : (m (N + k)).symm t with
        | none =>
          have hdiag := hm_right (N + k) t hm_orig
          linarith
        | some s =>
          rw [hm_orig, Option.bind_some] at hmk
          split_ifs at hmk with hs
          push Not at hs
          have hd := hm_pair (N + k) s t
            (((m (N + k)).eq_some_iff (a := s) (b := t)).mp hm_orig)
          have htri := dist_triangle (D₂.point t) (D₁.point s) (diagonalProj (D₁.point s))
          have hproj := dist_diagonalProj_le_of_mem_diagonal (D₂.point t)
            (diagonalProj_mem_diagonal (D₁.point s))
          rw [dist_comm (D₂.point t) (D₁.point s)] at htri
          dsimp only [η] at hs
          linarith
      · push Not at ht
        linarith

/-- Sequence-parameterized version of `isBottleneckMatched_of_tendsto`. -/
theorem isBottleneckMatched_of_tendsto_seq (D₁ D₂ : LocallyFiniteDiagram) {δ : ℕ → ℝ} {δLim : ℝ}
    (hδLim : 0 ≤ δLim) (hδ : Filter.Tendsto δ Filter.atTop (nhds δLim))
    (hm : ∀ k : ℕ, IsBottleneckMatched D₁ D₂ (δ k)) :
    IsBottleneckMatched D₁ D₂ δLim := by
  refine isBottleneckMatched_of_tendsto D₁ D₂ hδLim fun n ↦ ?_
  have hev : ∀ᶠ k in Filter.atTop, δ k < δLim + 1 / ((n : ℝ) + 1) :=
    (tendsto_order.mp hδ).right _ (lt_add_of_pos_right _ (by positivity))
  rcases hev.exists with ⟨k, hk⟩
  exact (hm k).mono hk.le

/-- Zero-threshold bottleneck matching forces equality of persistence diagrams. -/
theorem eq_of_isBottleneckMatched_zero {D₁ D₂ : LocallyFiniteDiagram}
    (hm : IsBottleneckMatched D₁ D₂ 0) : D₁ = D₂ :=
  eq_of_isBottleneckMatched_inv_nat D₁ D₂ fun n ↦ hm.mono (by positivity)

/-- **Separation lower bound from multiplicity divisibility**: if every multiplicity in $D_2$ is
divisible by $n \in \mathbb{N}$ while $D_1$ contains a point $p_0$ whose multiplicity is not
divisible by $n$, and all points of $D_1$ are at distance at least $\delta > 0$ from the diagonal
and from one another, then any bottleneck $\varepsilon$-matching between $D_1$ and $D_2$ requires
$\delta / 2 \le \varepsilon$. -/
theorem le_of_not_dvd_mult {D₁ D₂ : LocallyFiniteDiagram} {n : ℕ}
    (hdvd : ∀ q ∈ D₂.supp, n ∣ D₂.mult q) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D₁.supp)
    (hndvd : ¬ n ∣ D₁.mult p₀) {δ : ℝ} (hδ_pos : 0 < δ)
    (hdiag : ∀ p ∈ D₁.supp, δ ≤ dist p (diagonalProj p))
    (hsep : ∀ p₁ ∈ D₁.supp, ∀ p₂ ∈ D₁.supp, p₁ ≠ p₂ → δ ≤ dist p₁ p₂)
    (ε : ℝ) (hm : IsBottleneckMatched D₁ D₂ ε) : δ / 2 ≤ ε := by
  classical
  by_contra hlt
  push Not at hlt
  rcases hm with ⟨_, m, hpair, hleft, hright⟩
  let P := {s : D₁.Slot // D₁.point s = p₀}
  have hP_fwd : ∀ s : P, ∃ t : D₂.Slot, m s.val = some t := by
    intro s
    rcases hms : m s.val with _ | t
    · have h1 := hleft s.val hms
      have h2 := hdiag p₀ hp₀
      rw [s.property] at h1
      linarith
    · exact ⟨t, rfl⟩
  choose f hf using hP_fwd
  let S : Finset (ℝ × ℝ) := Finset.univ.image (fun s : P ↦ D₂.point (f s))
  let Q' := Σ q : S, Fin (D₂.mult q.val)
  have hQ'_fwd : ∀ u : Q', ∃ s : P, m.symm ⟨u.1.val, u.2⟩ = some s.val := by
    rintro ⟨⟨q, hqS⟩, k⟩
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hqS
    rcases hqS with ⟨s₂, rfl⟩
    let t₀ : D₂.Slot := ⟨D₂.point (f s₂), k⟩
    have ht₀_pt : D₂.point t₀ = D₂.point (f s₂) := rfl
    rcases hmt : m.symm t₀ with _ | s₁
    · have h1 := hright t₀ hmt
      have h2 := hpair s₂.val (f s₂) (hf s₂)
      have h3 := hdiag p₀ hp₀
      have htri := dist_triangle p₀ (D₂.point (f s₂)) (diagonalProj (D₂.point t₀))
      have hproj := dist_diagonalProj_le_of_mem_diagonal p₀
        (diagonalProj_mem_diagonal (D₂.point t₀))
      rw [s₂.property] at h2
      rw [ht₀_pt] at h1 htri hproj
      linarith
    · by_cases hs₁_eq : D₁.point s₁ = p₀
      · exact ⟨⟨s₁, hs₁_eq⟩, rfl⟩
      · have h1 := hpair s₁ t₀ ((m.eq_some_iff (a := s₁) (b := t₀)).mp hmt)
        have h2 := hpair s₂.val (f s₂) (hf s₂)
        have h3 := hsep (D₁.point s₁) (D₁.point_mem_supp s₁) p₀ hp₀ hs₁_eq
        have htri := dist_triangle (D₁.point s₁) (D₂.point t₀) p₀
        rw [ht₀_pt] at h1 htri
        rw [s₂.property, dist_comm p₀ (D₂.point (f s₂))] at h2
        linarith
  choose g hg using hQ'_fwd
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ heq
    have h1 : m (g u₂).val = some ⟨u₁.1.val, u₁.2⟩ :=
      (m.eq_some_iff (a := (g u₂).val) (b := ⟨u₁.1.val, u₁.2⟩)).mp (by rw [← heq]; exact hg u₁)
    have h2 : m (g u₂).val = some ⟨u₂.1.val, u₂.2⟩ :=
      (m.eq_some_iff (a := (g u₂).val) (b := ⟨u₂.1.val, u₂.2⟩)).mp (hg u₂)
    have hslot : (⟨u₁.1.val, u₁.2⟩ : D₂.Slot) = ⟨u₂.1.val, u₂.2⟩ :=
      Option.some.inj (h1.symm.trans h2)
    have hq : u₁.1 = u₂.1 := Subtype.ext (congrArg Sigma.fst hslot)
    exact Sigma.ext hq (Sigma.mk.inj_iff.mp hslot).2
  have hg_surj : Function.Surjective g := by
    intro s
    have hmem : D₂.point (f s) ∈ S :=
      Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
    let u : Q' := ⟨⟨D₂.point (f s), hmem⟩, (f s).2⟩
    refine ⟨u, Subtype.ext ?_⟩
    have h1 : m.symm ⟨u.1.val, u.2⟩ = some (g u).val := hg u
    have h2 : m.symm ⟨u.1.val, u.2⟩ = some s.val :=
      (m.eq_some_iff (a := s.val) (b := ⟨u.1.val, u.2⟩)).mpr (hf s)
    exact Option.some.inj (h1.symm.trans h2)
  have hcard : Fintype.card Q' = Fintype.card P :=
    Fintype.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
  rw [D₁.card_fiberSlot p₀] at hcard
  have hQ'_card : Fintype.card Q' = ∑ q ∈ S, D₂.mult q := by
    rw [Fintype.card_sigma]
    simp [Finset.sum_attach]
  rw [hQ'_card] at hcard
  apply hndvd
  rw [← hcard]
  refine Finset.dvd_sum fun q hqS ↦ ?_
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hqS
  rcases hqS with ⟨s, rfl⟩
  exact hdvd _ (D₂.point_mem_supp (f s))

end AlgebraicTopology

