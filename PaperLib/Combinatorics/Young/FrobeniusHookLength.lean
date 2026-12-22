module

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Derangements.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Frobenius Hook-Length Identity and Derangement-Invariant Subset Bound

This module establishes combinatorial identities and degree lower bounds underlying derangement
character estimates for the symmetric group:

1. **Square-root binomial bound on derangement-invariant subsets**
   (`Equiv.Perm.card_derangementInvariantFinsets_sq_le_choose`): for any finite type $\alpha$,
   any derangement $\sigma \in \mathrm{derangements}(\alpha)$, and any $k \in \mathbb{N}$, the
   number of $k$-element $\sigma$-invariant subsets of $\alpha$ has square at most
   $\binom{|\alpha|}{k}$.
2. **Frobenius-coordinate hook-length identity**
   (`YoungDiagram.prod_hookLength_mul_prod_frobenius`): for any Young diagram $\mu$ of Durfee
   rank $d = \mu.\mathrm{durfee}$ with Frobenius arms $a_i$ and legs $b_i$,
   $$\left(\prod_{c \in \mu} h_\mu(c)\right) \prod_{0 \le i < j < d} (a_i - a_j)(b_i - b_j)
     = \left(\prod_{i=0}^{d-1} a_i!\, b_i!\right)
       \prod_{i=0}^{d-1} \prod_{j=0}^{d-1} (a_i + b_j + 1).$$
3. **Monotonicity and hook-length lower bounds on standard Young tableau counts**:
   `YoungDiagram.standardCount_mono`, `YoungDiagram.exists_le_card_eq_rowLen_zero_eq`,
   `YoungDiagram.standardCount_ge_pow_of_sub_rowLen_le`,
   `YoungDiagram.standardCount_ge_two_pow_of_small_edges`, and
   `YoungDiagram.standardCount_ge_of_durfee`.

## Main declarations

- `Equiv.Perm.card_derangementInvariantFinsets_sq_le_choose`.
- `YoungDiagram.prod_hookLength_mul_prod_frobenius`.
- `YoungDiagram.standardCount_mono`, `YoungDiagram.exists_le_card_eq_rowLen_zero_eq`.
- `YoungDiagram.standardCount_ge_pow_of_sub_rowLen_le`,
  `YoungDiagram.standardCount_ge_two_pow_of_small_edges`,
  `YoungDiagram.standardCount_ge_of_durfee`.
-/

public section

open scoped BigOperators Nat

/-! ### 1. Square-Root Binomial Bound for Derangement-Invariant Subsets -/

namespace Equiv.Perm

private lemma choose_mul_choose_le_step {m k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    m.choose k * m.choose (k - r) ≤ m.choose (k - 1) * m.choose (k - r + 1) := by
  rcases lt_or_ge m k with hmk | hkm
  · simp [Nat.choose_eq_zero_of_lt hmk]
  · obtain ⟨a, ha⟩ : ∃ a, k = a + r := ⟨k - r, (Nat.sub_add_cancel hrk).symm⟩
    obtain ⟨b, hb⟩ : ∃ b, m = k + b := ⟨m - k, (Nat.add_sub_cancel' hkm).symm⟩
    obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
    have hk1 : k - 1 = a + c := by omega
    have hkr : k - (c + 1) = a := by omega
    have heq1 : m.choose ((a + c) + 1) * ((a + c) + 1) = m.choose (a + c) * (b + 1) := by
      have h := Nat.choose_succ_right_eq m (a + c)
      have hm_sub : m - (a + c) = b + 1 := by omega
      rwa [hm_sub] at h
    have heq2 : m.choose (a + 1) * (a + 1) = m.choose a * (b + c + 1) := by
      have h := Nat.choose_succ_right_eq m a
      have hm_sub : m - a = b + c + 1 := by omega
      rwa [hm_sub] at h
    have hk_eq : (a + c) + 1 = k := by omega
    rw [hk_eq] at heq1
    rw [hk1, hkr]
    have hprod : (m.choose k * m.choose a) * (k * (b + c + 1)) =
        (m.choose (a + c) * m.choose (a + 1)) * ((b + 1) * (a + 1)) := by
      calc (m.choose k * m.choose a) * (k * (b + c + 1))
          = (m.choose k * k) * (m.choose a * (b + c + 1)) := by ring
        _ = (m.choose (a + c) * (b + 1)) * (m.choose (a + 1) * (a + 1)) := by rw [heq1, heq2]
        _ = (m.choose (a + c) * m.choose (a + 1)) * ((b + 1) * (a + 1)) := by ring
    have hle_fac : (b + 1) * (a + 1) ≤ k * (b + c + 1) := by
      rw [mul_comm (b + 1), ha]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hpos : 0 < k * (b + c + 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_mul_le_mul_right (hprod.trans_le (Nat.mul_le_mul_left _ hle_fac)) hpos

private lemma sqrt_choose_add_sq_le {m k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    (Real.sqrt (m.choose k : ℝ) + Real.sqrt (m.choose (k - r) : ℝ)) ^ 2 ≤
      ((m + r).choose k : ℝ) := by
  have hvan : (m + r).choose k = ∑ j ∈ Finset.range (r + 1), r.choose j * m.choose (k - j) := by
    rw [add_comm m r, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ r.choose i * m.choose j]
    rcases le_or_gt k r with hkr | hkr
    · have hk_eq : k = r := by omega
      subst hk_eq
      rfl
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : r < j), zero_mul]
  have hstep : (m.choose k : ℝ) * (m.choose (k - r) : ℝ) ≤
      (m.choose (k - 1) : ℝ) * (m.choose (k - r + 1) : ℝ) := by
    exact_mod_cast choose_mul_choose_le_step (by omega) hrk
  have hsqrt_step : Real.sqrt (m.choose k : ℝ) * Real.sqrt (m.choose (k - r) : ℝ) ≤
      Real.sqrt ((m.choose (k - 1) : ℝ) * (m.choose (k - r + 1) : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hstep
  have hexp : (Real.sqrt (m.choose k : ℝ) + Real.sqrt (m.choose (k - r) : ℝ)) ^ 2 =
      (m.choose k : ℝ) + 2 * (Real.sqrt (m.choose k : ℝ) * Real.sqrt (m.choose (k - r) : ℝ)) +
        (m.choose (k - r) : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (m.choose k)),
      Real.sq_sqrt (Nat.cast_nonneg (m.choose (k - r)))]
  rw [hexp]
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hsum2 : (m + 2).choose k = m.choose k + 2 * m.choose (k - 1) + m.choose (k - 2) := by
      rw [hvan]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.sub_zero, one_mul, Nat.choose_one_right, Nat.choose_self]
    have hkr2 : k - 2 + 1 = k - 1 := by omega
    rw [hkr2, Real.sqrt_mul_self (by positivity)] at hsqrt_step
    have hsumR : (((m + 2).choose k : ℕ) : ℝ) =
        (m.choose k : ℝ) + 2 * (m.choose (k - 1) : ℝ) + (m.choose (k - 2) : ℝ) := by
      exact_mod_cast hsum2
    linarith
  · have hsub : ({0, 1, r - 1, r} : Finset ℕ) ⊆ Finset.range (r + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    have h4 : ∑ j ∈ ({0, 1, r - 1, r} : Finset ℕ), r.choose j * m.choose (k - j) ≤
        (m + r).choose k := by
      rw [hvan]
      exact Finset.sum_le_sum_of_subset hsub
    have hcard4 : ∑ j ∈ ({0, 1, r - 1, r} : Finset ℕ), r.choose j * m.choose (k - j) =
        m.choose k + r * m.choose (k - 1) + r * m.choose (k - (r - 1)) + m.choose (k - r) := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      have hr1 : r.choose (r - 1) = r := by
        conv_lhs => rw [← Nat.choose_symm (by omega : r - 1 ≤ r)]
        have hsub1 : r - (r - 1) = 1 := by omega
        rw [hsub1, Nat.choose_one_right]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.choose_one_right, hr1,
        Nat.choose_self]
      ring
    have hksub : k - (r - 1) = k - r + 1 := by omega
    rw [hksub] at hcard4
    have h4R : (m.choose k : ℝ) + (r : ℝ) * (m.choose (k - 1) : ℝ) +
        (r : ℝ) * (m.choose (k - r + 1) : ℝ) + (m.choose (k - r) : ℝ) ≤
        ((m + r).choose k : ℝ) := by
      exact_mod_cast hcard4 ▸ h4
    have hamgm : 2 * Real.sqrt ((m.choose (k - 1) : ℝ) * (m.choose (k - r + 1) : ℝ)) ≤
        (m.choose (k - 1) : ℝ) + (m.choose (k - r + 1) : ℝ) := by
      have hsq : 0 ≤ (Real.sqrt (m.choose (k - 1) : ℝ) -
          Real.sqrt (m.choose (k - r + 1) : ℝ)) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul (by positivity)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (m.choose (k - 1))),
        Real.sq_sqrt (Nat.cast_nonneg (m.choose (k - r + 1)))]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hnonneg : 0 ≤ (m.choose (k - 1) : ℝ) + (m.choose (k - r + 1) : ℝ) := by positivity
    nlinarith

private lemma orbitFinset_properties {α : Type*} [Finite α]
    {σ : Equiv.Perm α} (hσ : σ ∈ derangements α) (x₀ : α) :
    ∃ O : Finset α, 2 ≤ O.card ∧ x₀ ∈ O ∧
      (∀ y, y ∈ O ↔ σ y ∈ O) ∧
      (∀ A : Finset α, A.map σ.toEmbedding = A → _root_.Disjoint O A ∨ O ⊆ A) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let n := Fintype.card α
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨x₀⟩
  let O : Finset α := Finset.univ.image fun m : Fin n ↦ (σ ^ (m : ℕ)) x₀
  have hx₀ : x₀ ∈ O := Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hσ x₀ (hsub.elim _ _)
  have hσx₀ : σ x₀ ∈ O := Finset.mem_image.mpr ⟨⟨1, hn2⟩, Finset.mem_univ _, by simp⟩
  have hcard2 : 2 ≤ O.card :=
    Finset.one_lt_card_iff.mpr ⟨σ x₀, x₀, hσx₀, hx₀, hσ x₀⟩
  have hpow_n : (σ ^ n) x₀ ∈ O := by
    obtain ⟨i, j, hij, heq⟩ : ∃ i j : Fin (n + 1), i ≠ j ∧
        (σ ^ (i : ℕ)) x₀ = (σ ^ (j : ℕ)) x₀ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (n + 1) ↦ (σ ^ (m : ℕ)) x₀) (by simp [n])
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    have hper : (σ ^ ((j : ℕ) - (i : ℕ))) x₀ = x₀ := by
      have h1 : (σ ^ (i : ℕ)) ((σ ^ ((j : ℕ) - (i : ℕ))) x₀) = (σ ^ (i : ℕ)) x₀ := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, ← heq]
      exact (σ ^ (i : ℕ)).injective h1
    have hlt_n : n - ((j : ℕ) - (i : ℕ)) < n := by omega
    have hsplit : (σ ^ n) x₀ = (σ ^ (n - ((j : ℕ) - (i : ℕ)))) x₀ := by
      conv_lhs => rw [show n = (n - ((j : ℕ) - (i : ℕ))) + ((j : ℕ) - (i : ℕ)) by omega]
      rw [pow_add, Perm.mul_apply, hper]
    rw [hsplit]
    exact Finset.mem_image.mpr ⟨⟨n - ((j : ℕ) - (i : ℕ)), hlt_n⟩, Finset.mem_univ _, rfl⟩
  have hmap_sub : O.map σ.toEmbedding ⊆ O := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    change σ ((σ ^ (m : ℕ)) x₀) ∈ O
    have hpow_succ : σ ((σ ^ (m : ℕ)) x₀) = (σ ^ ((m : ℕ) + 1)) x₀ := by
      rw [pow_succ', Perm.mul_apply]
    rw [hpow_succ]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt m.isLt) with hlt | heq
    · exact Finset.mem_image.mpr ⟨⟨(m : ℕ) + 1, hlt⟩, Finset.mem_univ _, rfl⟩
    · change (m : ℕ) + 1 = n at heq
      rw [heq]; exact hpow_n
  have hmap_eq : O.map σ.toEmbedding = O :=
    Finset.eq_of_subset_of_card_le hmap_sub (by simp)
  have hiff : ∀ y, y ∈ O ↔ σ y ∈ O := fun y ↦ by
    constructor
    · intro hy; rw [← hmap_eq]; exact Finset.mem_map_of_mem _ hy
    · intro hσy
      rw [← hmap_eq] at hσy
      rcases Finset.mem_map.mp hσy with ⟨z, hz, hzy⟩
      rwa [← σ.injective hzy]
  refine ⟨O, hcard2, hx₀, hiff, fun A hA ↦ ?_⟩
  by_cases hdisj : _root_.Disjoint O A
  · exact Or.inl hdisj
  · right
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨y, hyO, hyA⟩
    have hA_iff : ∀ z, z ∈ A ↔ σ z ∈ A := fun z ↦ by
      constructor
      · intro hz; rw [← hA]; exact Finset.mem_map_of_mem _ hz
      · intro hσz
        rw [← hA] at hσz
        rcases Finset.mem_map.mp hσz with ⟨w, hw, hwz⟩
        rwa [← σ.injective hwz]
    have hpow_mem : ∀ (z : α), z ∈ A → ∀ t : ℕ, (σ ^ t) z ∈ A := by
      intro z hz t
      induction t with
      | zero => simpa using hz
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (hA_iff _).mp ih
    rcases Finset.mem_image.mp hyO with ⟨m, _, rfl⟩
    have hx₀A : x₀ ∈ A := by
      let c := Fintype.card (Perm α)
      have hc_pos : 0 < c := Fintype.card_pos
      let t := c - (m : ℕ) % c
      have ht : (σ ^ t) ((σ ^ (m : ℕ)) x₀) = x₀ := by
        rw [← Perm.mul_apply, ← pow_add]
        have hmod_lt : (m : ℕ) % c < c := Nat.mod_lt _ hc_pos
        have hsum_eq : t + (m : ℕ) = c * ((m : ℕ) / c + 1) := by
          have hdiv := Nat.div_add_mod (m : ℕ) c
          rw [mul_add, mul_one]
          omega
        rw [hsum_eq, pow_mul, pow_card_eq_one, one_pow, Perm.one_apply]
      rw [← ht]
      exact hpow_mem _ hyA t
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨l, _, rfl⟩
    exact hpow_mem x₀ hx₀A l

/-- **Square-Root Binomial Bound for Derangement-Invariant Subsets**: for any finite type $\alpha$,
any derangement $\sigma \in \mathrm{derangements}(\alpha)$, and any $k \in \mathbb{N}$, the number
of $k$-element subsets $A \subseteq \alpha$ invariant under $\sigma$ satisfies
$\#\{A \subseteq \alpha : |A| = k,\, \sigma(A) = A\}^2 \le \binom{|\alpha|}{k}$. -/
theorem card_derangementInvariantFinsets_sq_le_choose {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hσ : σ ∈ derangements α) (k : ℕ) :
    ((Finset.univ.filter fun A : Finset α ↦
        A.card = k ∧ A.map σ.toEmbedding = A).card) ^ 2 ≤
      (Fintype.card α).choose k := by
  suffices hreal : (((Finset.univ.filter fun A : Finset α ↦
        A.card = k ∧ A.map σ.toEmbedding = A).card : ℝ)) ≤
      Real.sqrt ((Fintype.card α).choose k : ℝ) by
    have hsq := mul_self_le_mul_self (by positivity) hreal
    rw [Real.mul_self_sqrt (by positivity)] at hsq
    rw [sq]
    exact_mod_cast hsq
  generalize hn : Fintype.card α = n
  induction n using Nat.strong_induction_on generalizing α k with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hcard1 : (Finset.univ.filter fun A : Finset α ↦
            A.card = 0 ∧ A.map σ.toEmbedding = A).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun A _ B _ ↦ ?_
          rw [Finset.eq_empty_of_isEmpty A, Finset.eq_empty_of_isEmpty B]
        simp only [Nat.choose_self, Nat.cast_one, Real.sqrt_one]
        exact_mod_cast hcard1
      · have hcard0 : (Finset.univ.filter fun A : Finset α ↦
            A.card = k ∧ A.map σ.toEmbedding = A) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A _ ⟨hAc, _⟩
          rw [Finset.eq_empty_of_isEmpty A, Finset.card_empty] at hAc
          omega
        rw [hcard0, Finset.card_empty, Nat.cast_zero]
        positivity
    · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨O, hr2, _, hO_iff, hO_dich⟩ := orbitFinset_properties hσ x₀
      let r := O.card
      let β := {z : α // z ∉ O}
      have hcard_O_le : r ≤ n := by rw [← hn]; exact Finset.card_le_univ O
      have hcard_β : Fintype.card β = n - r := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hn]
      let σ' : Equiv.Perm β :=
        { toFun := fun z ↦ ⟨σ z.val, fun hmem ↦ z.property ((hO_iff z.val).mpr hmem)⟩
          invFun := fun z ↦ ⟨σ⁻¹ z.val, fun hmem ↦ z.property (by
            have := (hO_iff (σ⁻¹ z.val)).mp hmem
            simpa using this)⟩
          left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z.val)
          right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply z.val) }
      have hσ' : σ' ∈ derangements β := fun z hz ↦
        hσ z.val (congrArg Subtype.val hz)
      set S := Finset.univ.filter fun A : Finset α ↦ A.card = k ∧ A.map σ.toEmbedding = A
      set S₀ := S.filter fun A ↦ _root_.Disjoint O A
      set S₁ := S.filter fun A ↦ O ⊆ A
      have hS_union : S = S₀ ∪ S₁ := by
        ext A
        simp only [S₀, S₁, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hA
          rcases hO_dich A hA.2 with hdisj | hsub
          · exact Or.inl ⟨hA, hdisj⟩
          · exact Or.inr ⟨hA, hsub⟩
        · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
      have hS_le : S.card ≤ S₀.card + S₁.card := by
        rw [hS_union]; exact Finset.card_union_le _ _
      have hS₀_le : S₀.card ≤ (Finset.univ.filter fun B : Finset β ↦
          B.card = k ∧ B.map σ'.toEmbedding = B).card := by
        refine Finset.card_le_card_of_injOn
          (fun A ↦ Finset.univ.filter fun z : β ↦ z.val ∈ A)
          (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
        · simp only [Finset.mem_coe, S₀, S, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
          rcases hA with ⟨⟨hAc, hAmap⟩, hdisj⟩
          have hsub : A ⊆ Finset.univ.filter (· ∉ O) := fun x hx ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hx⟩
          have hmap_back : (Finset.univ.filter fun z : β ↦ z.val ∈ A).map
              (Function.Embedding.subtype _) = A := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coe_subtype, Subtype.exists]
            exact ⟨fun ⟨_, _, h1, h2⟩ ↦ h2 ▸ h1, fun hx ↦
              ⟨x, (Finset.mem_filter.mp (hsub hx)).2, hx, rfl⟩⟩
          refine ⟨?_, ?_⟩
          · have hc := congrArg Finset.card hmap_back
            simpa using hc.trans hAc
          · ext z
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w, hw, rfl⟩
              change σ w.val ∈ A
              rw [← hAmap]; exact Finset.mem_map_of_mem _ hw
            · intro hz
              refine ⟨σ'.symm z, ?_, σ'.apply_symm_apply z⟩
              change σ⁻¹ z.val ∈ A
              have hmem : σ (σ⁻¹ z.val) ∈ A := by simpa using hz
              rw [← hAmap] at hmem
              rcases Finset.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
              rwa [← σ.injective hu_eq]
        · simp only [Finset.mem_coe, S₀, S, Finset.mem_filter] at hA₁ hA₂
          ext x
          by_cases hxO : x ∈ O
          · exact iff_of_false (Finset.disjoint_left.mp hA₁.2 hxO)
              (Finset.disjoint_left.mp hA₂.2 hxO)
          · have hmem := Finset.ext_iff.mp heq ⟨x, hxO⟩
            simpa using hmem
      have hih₀ : ((S₀.card : ℕ) : ℝ) ≤ Real.sqrt ((n - r).choose k : ℝ) := by
        have hlt : n - r < n := by omega
        exact (Nat.cast_le.mpr hS₀_le).trans (ih (n - r) hlt hσ' k hcard_β)
      rcases lt_or_ge k r with hkr | hrk
      · have hS₁_empty : S₁ = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A hA hsub
          simp only [S, Finset.mem_filter] at hA
          have hle := Finset.card_le_card hsub
          change r ≤ A.card at hle
          omega
        rw [hS₁_empty, Finset.card_empty, add_zero] at hS_le
        refine (Nat.cast_le.mpr hS_le).trans (hih₀.trans (Real.sqrt_le_sqrt ?_))
        exact_mod_cast Nat.choose_mono k (Nat.sub_le n r)
      · have hS₁_le : S₁.card ≤ (Finset.univ.filter fun B : Finset β ↦
            B.card = k - r ∧ B.map σ'.toEmbedding = B).card := by
          refine Finset.card_le_card_of_injOn
            (fun A ↦ Finset.univ.filter fun z : β ↦ z.val ∈ A)
            (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
          · simp only [Finset.mem_coe, S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            rcases hA with ⟨⟨hAc, hAmap⟩, hsubO⟩
            have hmap_back : (Finset.univ.filter fun z : β ↦ z.val ∈ A).map
                (Function.Embedding.subtype _) = A \ O := by
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_sdiff]
              exact ⟨fun ⟨_, hxO, hxA, hxeq⟩ ↦ ⟨hxeq ▸ hxA, hxeq ▸ hxO⟩,
                fun ⟨hxA, hxO⟩ ↦ ⟨x, hxO, hxA, rfl⟩⟩
            refine ⟨?_, ?_⟩
            · have hc := congrArg Finset.card hmap_back
              rw [Finset.card_map, Finset.card_sdiff_of_subset hsubO, hAc] at hc
              exact hc
            · ext z
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨w, hw, rfl⟩
                change σ w.val ∈ A
                rw [← hAmap]; exact Finset.mem_map_of_mem _ hw
              · intro hz
                refine ⟨σ'.symm z, ?_, σ'.apply_symm_apply z⟩
                change σ⁻¹ z.val ∈ A
                have hmem : σ (σ⁻¹ z.val) ∈ A := by simpa using hz
                rw [← hAmap] at hmem
                rcases Finset.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
                rwa [← σ.injective hu_eq]
          · simp only [Finset.mem_coe, S₁, S, Finset.mem_filter] at hA₁ hA₂
            ext x
            by_cases hxO : x ∈ O
            · exact iff_of_true (hA₁.2 hxO) (hA₂.2 hxO)
            · have hmem := Finset.ext_iff.mp heq ⟨x, hxO⟩
              simpa using hmem
        have hih₁ : ((S₁.card : ℕ) : ℝ) ≤ Real.sqrt ((n - r).choose (k - r) : ℝ) := by
          have hlt : n - r < n := by omega
          exact (Nat.cast_le.mpr hS₁_le).trans (ih (n - r) hlt hσ' (k - r) hcard_β)
        have hsum_le : (S.card : ℝ) ≤
            Real.sqrt ((n - r).choose k : ℝ) + Real.sqrt ((n - r).choose (k - r) : ℝ) := by
          have hcast : (S.card : ℝ) ≤ (S₀.card : ℝ) + (S₁.card : ℝ) := by exact_mod_cast hS_le
          linarith
        refine hsum_le.trans ?_
        have hsq := sqrt_choose_add_sq_le (m := n - r) hr2 hrk
        rw [Nat.sub_add_cancel hcard_O_le] at hsq
        have hle := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at hle

end Equiv.Perm

/-! ### 2. Frobenius-Coordinate Hook-Length Product Identity -/

namespace YoungDiagram

private lemma prod_hookLength_durfeeRightArm (μ : YoungDiagram) :
    (∏ c ∈ μ.durfeeRightArm.cells, μ.hookLength (c.2, μ.durfee + c.1)) *
      (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (μ.frobeniusArm i - μ.frobeniusArm j)) =
    ∏ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i).factorial := by
  let ν := μ.durfeeRightArm.transpose
  have hν_col : ν.colLen 0 ≤ μ.durfee := by
    rw [colLen_transpose]
    exact μ.durfeeRightArm_rowLen_zero_le
  have hν_row : ∀ i, ν.rowLen i = μ.rowLen i - μ.durfee := fun i ↦ by
    apply le_antisymm
    · by_cases hpos : 0 < ν.rowLen i
      · have hmem : (i, ν.rowLen i - 1) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
        rw [mem_transpose, Prod.swap_prod_mk, mem_durfeeRightArm] at hmem
        have hlt := mem_iff_lt_rowLen.mp hmem
        dsimp only at hlt
        omega
      · omega
    · by_cases hle : μ.durfee < μ.rowLen i
      · have hmem : (i, μ.rowLen i - 1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
        have hmem' : (i, μ.rowLen i - 1 - μ.durfee) ∈ ν := by
          rw [mem_transpose, Prod.swap_prod_mk, mem_durfeeRightArm]
          dsimp only
          rwa [show μ.durfee + (μ.rowLen i - 1 - μ.durfee) = μ.rowLen i - 1 by omega]
        have hlt := mem_iff_lt_rowLen.mp hmem'
        omega
      · omega
  have hν_colLen : ∀ k, ν.colLen k = μ.colLen (μ.durfee + k) := fun k ↦ by
    apply le_antisymm
    · by_cases hpos : 0 < ν.colLen k
      · have hmem : (ν.colLen k - 1, k) ∈ ν := mem_iff_lt_colLen.mpr (by omega)
        rw [mem_transpose, Prod.swap_prod_mk, mem_durfeeRightArm] at hmem
        have hlt := mem_iff_lt_colLen.mp hmem
        dsimp only at hlt
        omega
      · omega
    · by_cases hpos : 0 < μ.colLen (μ.durfee + k)
      · have hmem : (μ.colLen (μ.durfee + k) - 1, μ.durfee + k) ∈ μ :=
          mem_iff_lt_colLen.mpr (by omega)
        have hmem' : (μ.colLen (μ.durfee + k) - 1, k) ∈ ν := by
          rw [mem_transpose, Prod.swap_prod_mk, mem_durfeeRightArm]
          exact hmem
        have hlt := mem_iff_lt_colLen.mp hmem'
        omega
      · omega
  have hhook_eq : ∀ c ∈ μ.durfeeRightArm.cells,
      μ.hookLength (c.2, μ.durfee + c.1) = ν.hookLength (c.2, c.1) := by
    intro c hc
    have hc_mem : (c.2, c.1) ∈ ν := mem_transpose.mpr ((mem_cells _).mp hc)
    have hlt_row : c.1 < ν.rowLen c.2 := mem_iff_lt_rowLen.mp hc_mem
    have hlt_col : c.2 < ν.colLen c.1 := mem_iff_lt_colLen.mp hc_mem
    rw [hookLength_def, hookLength_def, armLength_def, armLength_def, legLength_def, legLength_def]
    dsimp only
    rw [hν_row c.2] at hlt_row
    rw [hν_colLen c.1] at hlt_col
    rw [hν_row c.2, hν_colLen c.1]
    omega
  have hprod_cells : ∏ c ∈ μ.durfeeRightArm.cells, μ.hookLength (c.2, μ.durfee + c.1) =
      ∏ x ∈ ν.cells, ν.hookLength x := by
    rw [Finset.prod_congr rfl hhook_eq]
    refine Finset.prod_nbij Prod.swap (fun c hc ↦ ?_)
      (fun a _ b _ h ↦ Prod.swap_injective h)
      (fun x hx ↦ ⟨x.swap, ?_, Prod.swap_swap x⟩) (fun _ _ ↦ rfl)
    · exact (mem_cells _).mpr (mem_transpose.mpr ((mem_cells _).mp hc))
    · exact (mem_cells _).mpr (mem_transpose.mp ((mem_cells _).mp hx))
  have hbeta : ∀ i < μ.durfee, ν.betaNumber μ.durfee i = μ.frobeniusArm i := fun i hi ↦ by
    rw [betaNumber_def, frobeniusArm_eq_durfeeRightArm_add hi]
    have hcol_eq : μ.durfeeRightArm.colLen i = ν.rowLen i := (rowLen_transpose _ i).symm
    rw [hcol_eq]
  have hmain := prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial ν hν_col
  have hvan_eq : (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (μ.frobeniusArm i - μ.frobeniusArm j)) =
      ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (ν.betaNumber μ.durfee i - ν.betaNumber μ.durfee j) := by
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    rw [hbeta i hi, hbeta j hj.2]
  have hfac_eq : (∏ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i).factorial) =
      ∏ i ∈ Finset.range μ.durfee, (ν.betaNumber μ.durfee i).factorial := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hbeta i hi]
  rw [hprod_cells, hvan_eq, hfac_eq, hmain]

/-- **Frobenius-Coordinate Hook-Length Formula**: for every Young diagram $\mu$ of Durfee rank
$d = \mu.\mathrm{durfee}$ with Frobenius arms $a_i = \mu.\mathrm{frobeniusArm}(i)$ and legs
$b_i = \mu.\mathrm{frobeniusLeg}(i)$,
$$\left(\prod_{c \in \mu} h_\mu(c)\right) \prod_{0 \le i < j < d} (a_i - a_j)(b_i - b_j)
  = \left(\prod_{i=0}^{d-1} a_i!\, b_i!\right)
    \prod_{i=0}^{d-1} \prod_{j=0}^{d-1} (a_i + b_j + 1).$$
-/
theorem prod_hookLength_mul_prod_frobenius (μ : YoungDiagram) :
    (∏ c ∈ μ.cells, μ.hookLength c) *
      (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (μ.frobeniusArm i - μ.frobeniusArm j) * (μ.frobeniusLeg i - μ.frobeniusLeg j)) =
    (∏ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i).factorial * (μ.frobeniusLeg i).factorial) *
      ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.range μ.durfee,
        (μ.frobeniusArm i + μ.frobeniusLeg j + 1) := by
  let embArm : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun c ↦ (c.2, μ.durfee + c.1), fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) h1⟩
  let embLeg : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun c ↦ (μ.durfee + c.1, c.2), fun a b h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) h2⟩
  have hcells : μ.cells = (Finset.range μ.durfee ×ˢ Finset.range μ.durfee) ∪
      (μ.durfeeRightArm.cells.map embArm ∪ μ.durfeeBottomLeg.cells.map embLeg) := by
    conv_lhs => rw [← ofDurfeeDecomp_durfee μ, ofDurfeeDecomp_def]
    simp only [Finset.union_assoc]
    rfl
  have hdisj1 : Disjoint (Finset.range μ.durfee ×ˢ Finset.range μ.durfee)
      (μ.durfeeRightArm.cells.map embArm ∪ μ.durfeeBottomLeg.cells.map embLeg) := by
    rw [Finset.disjoint_left]
    intro x hx hmem
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    rcases Finset.mem_union.mp hmem with ha | hl
    · rcases Finset.mem_map.mp ha with ⟨c, _, rfl⟩
      change c.2 < μ.durfee ∧ μ.durfee + c.1 < μ.durfee at hx
      omega
    · rcases Finset.mem_map.mp hl with ⟨c, _, rfl⟩
      change μ.durfee + c.1 < μ.durfee ∧ c.2 < μ.durfee at hx
      omega
  have hdisj2 : Disjoint (μ.durfeeRightArm.cells.map embArm)
      (μ.durfeeBottomLeg.cells.map embLeg) := by
    rw [Finset.disjoint_left]
    intro x ha hl
    rcases Finset.mem_map.mp ha with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_map.mp hl with ⟨c₂, _, heq⟩
    have hc₁' : (c₁.2, μ.durfee + c₁.1) ∈ μ := mem_durfeeRightArm.mp ((mem_cells _).mp hc₁)
    have hc₁_lt : c₁.2 < μ.durfee := by
      by_contra hge
      have hdd : (μ.durfee, μ.durfee) ∈ μ := μ.up_left_mem (by omega) (by omega) hc₁'
      exact Nat.lt_irrefl μ.durfee (lt_durfee_iff.mpr hdd)
    obtain ⟨h1, _⟩ := Prod.mk.inj heq
    change μ.durfee + c₂.1 = c₁.2 at h1
    omega
  have hprod_split : ∏ c ∈ μ.cells, μ.hookLength c =
      (∏ c ∈ Finset.range μ.durfee ×ˢ Finset.range μ.durfee, μ.hookLength c) *
      ((∏ c ∈ μ.durfeeRightArm.cells, μ.hookLength (c.2, μ.durfee + c.1)) *
        (∏ c ∈ μ.durfeeBottomLeg.cells, μ.hookLength (μ.durfee + c.1, c.2))) := by
    rw [hcells, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_map,
      Finset.prod_map]
    rfl
  have hsq_prod : ∏ c ∈ Finset.range μ.durfee ×ˢ Finset.range μ.durfee, μ.hookLength c =
      ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.range μ.durfee,
        (μ.frobeniusArm i + μ.frobeniusLeg j + 1) := by
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    have hij_mem : (i, j) ∈ μ := by
      have hdd : (μ.durfee - 1, μ.durfee - 1) ∈ μ := lt_durfee_iff.mp (by omega)
      exact μ.up_left_mem (by omega) (by omega) hdd
    have hii : (i, i) ∈ μ := lt_durfee_iff.mp hi
    have hjj : (j, j) ∈ μ := lt_durfee_iff.mp hj
    have hi_row : i < μ.rowLen i := mem_iff_lt_rowLen.mp hii
    have hj_col : j < μ.colLen j := mem_iff_lt_colLen.mp hjj
    have hj_row : j < μ.rowLen i := mem_iff_lt_rowLen.mp hij_mem
    have hi_col : i < μ.colLen j := mem_iff_lt_colLen.mp hij_mem
    rw [hookLength_def, armLength_def, legLength_def, frobeniusArm_eq_rowLen_sub,
      frobeniusLeg_eq_colLen_sub]
    dsimp only
    omega
  have harm := prod_hookLength_durfeeRightArm μ
  have hleg : (∏ c ∈ μ.durfeeBottomLeg.cells, μ.hookLength (μ.durfee + c.1, c.2)) *
      (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (μ.frobeniusLeg i - μ.frobeniusLeg j)) =
      ∏ i ∈ Finset.range μ.durfee, (μ.frobeniusLeg i).factorial := by
    have htr := prod_hookLength_durfeeRightArm μ.transpose
    simp only [durfee_transpose, durfeeRightArm_transpose, frobeniusArm_transpose] at htr
    rw [← htr]
    congr 1
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hswap := hookLength_transpose (μ := μ) (c := (c.2, μ.durfee + c.1))
    dsimp only [Prod.swap] at hswap
    exact hswap.symm
  have hvan_split : (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (μ.frobeniusArm i - μ.frobeniusArm j) * (μ.frobeniusLeg i - μ.frobeniusLeg j)) =
      (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
        (μ.frobeniusArm i - μ.frobeniusArm j)) *
        (∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
          (μ.frobeniusLeg i - μ.frobeniusLeg j)) := by
    simp_rw [Finset.prod_mul_distrib]
  have hfac_split : (∏ i ∈ Finset.range μ.durfee,
        (μ.frobeniusArm i).factorial * (μ.frobeniusLeg i).factorial) =
      (∏ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i).factorial) *
        (∏ i ∈ Finset.range μ.durfee, (μ.frobeniusLeg i).factorial) :=
    Finset.prod_mul_distrib
  rw [hprod_split, hsq_prod, hvan_split, hfac_split]
  calc
    ((∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.range μ.durfee,
        (μ.frobeniusArm i + μ.frobeniusLeg j + 1)) *
      ((∏ c ∈ μ.durfeeRightArm.cells, μ.hookLength (c.2, μ.durfee + c.1)) *
        ∏ c ∈ μ.durfeeBottomLeg.cells, μ.hookLength (μ.durfee + c.1, c.2))) *
      ((∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
          (μ.frobeniusArm i - μ.frobeniusArm j)) *
        ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
          (μ.frobeniusLeg i - μ.frobeniusLeg j))
      = ((∏ c ∈ μ.durfeeRightArm.cells, μ.hookLength (c.2, μ.durfee + c.1)) *
          ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
            (μ.frobeniusArm i - μ.frobeniusArm j)) *
        ((∏ c ∈ μ.durfeeBottomLeg.cells, μ.hookLength (μ.durfee + c.1, c.2)) *
          ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.Ico (i + 1) μ.durfee,
            (μ.frobeniusLeg i - μ.frobeniusLeg j)) *
        ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.range μ.durfee,
          (μ.frobeniusArm i + μ.frobeniusLeg j + 1) := by ring
    _ = ((∏ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i).factorial) *
          ∏ i ∈ Finset.range μ.durfee, (μ.frobeniusLeg i).factorial) *
        ∏ i ∈ Finset.range μ.durfee, ∏ j ∈ Finset.range μ.durfee,
          (μ.frobeniusArm i + μ.frobeniusLeg j + 1) := by rw [harm, hleg]

/-! ### 3. Monotonicity and Hook-Length Lower Bounds for Standard Tableau Counts -/

/-- `TauCeti.standardCount` is monotone with respect to Young diagram inclusion $\nu \le \mu$. -/
theorem standardCount_mono : Monotone TauCeti.standardCount := by
  intro ν μ hle
  generalize hk : μ.card - ν.card = k
  induction k generalizing μ with
  | zero =>
    have hcard_le : ν.card ≤ μ.card := Finset.card_le_card hle
    have hcard_eq : ν.cells.card = μ.cells.card := by
      change ν.card = μ.card
      omega
    have heq : ν = μ := YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle hcard_eq.ge)
    rw [heq]
  | succ k ih =>
    have hcard_lt : ν.card < μ.card := by
      have := Finset.card_le_card hle
      omega
    have hsdiff : (μ.cells \ ν.cells).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      change μ.card ≤ ν.card at this
      omega
    obtain ⟨c, hc_sd, hmax⟩ := (μ.cells \ ν.cells).exists_max_image (fun d ↦ d.1 + d.2) hsdiff
    rw [Finset.mem_sdiff, mem_cells, mem_cells] at hc_sd
    rcases hc_sd with ⟨hc_μ, hc_ν⟩
    have hc_corner : IsCorner μ c := by
      refine (isCorner_def μ c).mpr ⟨hc_μ, fun hr ↦ ?_, fun hb ↦ ?_⟩
      · have hr_ν : (c.1, c.2 + 1) ∉ ν := fun h ↦ hc_ν (ν.up_left_mem le_rfl (Nat.le_succ _) h)
        have h := hmax (c.1, c.2 + 1)
          (Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hr, mt (mem_cells _).mp hr_ν⟩)
        dsimp only at h
        omega
      · have hb_ν : (c.1 + 1, c.2) ∉ ν := fun h ↦ hc_ν (ν.up_left_mem (Nat.le_succ _) le_rfl h)
        have h := hmax (c.1 + 1, c.2)
          (Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hb, mt (mem_cells _).mp hb_ν⟩)
        dsimp only at h
        omega
    have hν_er : ν ≤ erase μ c := fun d hd ↦
      mem_erase.mpr ⟨hle hd, fun hcd ↦ hc_ν (ν.up_left_mem hcd.1 hcd.2 hd)⟩
    have hcard_er := hc_corner.card_erase
    have hstep1 := ih hν_er (by omega)
    have hstep2 : TauCeti.standardCount (erase μ c) ≤ TauCeti.standardCount μ := by
      rw [TauCeti.standardCount_eq_sum_corners (by omega : 0 < μ.card)]
      exact Finset.single_le_sum (f := fun x ↦ TauCeti.standardCount (erase μ x))
        (fun _ _ ↦ Nat.zero_le _) (mem_corners.mpr hc_corner)
    exact hstep1.trans hstep2

/-- For every Young diagram $\mu$ and every $k$ with $\mu_0 \le k \le |\mu|$, there exists a
subdiagram $\nu \le \mu$ of size $|\nu| = k$ preserving the first row ($\nu_0 = \mu_0$). -/
theorem exists_le_card_eq_rowLen_zero_eq {μ : YoungDiagram} {k : ℕ}
    (hk0 : μ.rowLen 0 ≤ k) (hk1 : k ≤ μ.card) :
    ∃ ν ≤ μ, ν.card = k ∧ ν.rowLen 0 = μ.rowLen 0 := by
  generalize ht : μ.card - k = t
  induction t generalizing μ with
  | zero =>
    exact ⟨μ, le_rfl, by omega, rfl⟩
  | succ t ih =>
    have hlt_card : μ.rowLen 0 < μ.card := by omega
    let Rpos := μ.cells.filter fun d ↦ 1 ≤ d.1
    have hne : Rpos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      let emb0 : ℕ ↪ ℕ × ℕ := ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hsub : μ.cells ⊆ (Finset.range (μ.rowLen 0)).map emb0 := by
        intro d hd
        have hd0 : d.1 = 0 := by have := hemp hd; omega
        have hj : d.2 < μ.rowLen 0 := by
          have hm : (0, d.2) ∈ μ := hd0 ▸ (mem_cells _).mp hd
          exact mem_iff_lt_rowLen.mp hm
        exact Finset.mem_map.mpr ⟨d.2, Finset.mem_range.mpr hj, Prod.ext hd0.symm rfl⟩
      have hcard : μ.card ≤ μ.rowLen 0 := by
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_map, Finset.card_range] at hle
      omega
    obtain ⟨c, hc_pos, hmax⟩ := Rpos.exists_max_image (fun d ↦ d.1 + d.2) hne
    rw [Finset.mem_filter, mem_cells] at hc_pos
    rcases hc_pos with ⟨hc_μ, hc1⟩
    have hc_corner : IsCorner μ c := by
      refine (isCorner_def μ c).mpr ⟨hc_μ, fun hr ↦ ?_, fun hb ↦ ?_⟩
      · have h := hmax (c.1, c.2 + 1)
          (Finset.mem_filter.mpr ⟨(mem_cells _).mpr hr, hc1⟩)
        dsimp only at h; omega
      · have h := hmax (c.1 + 1, c.2)
          (Finset.mem_filter.mpr ⟨(mem_cells _).mpr hb, by omega⟩)
        dsimp only at h; omega
    set μ' := erase μ c
    have hcard_er : μ'.card + 1 = μ.card := hc_corner.card_erase
    have hrow0 : μ'.rowLen 0 = μ.rowLen 0 := by
      apply le_antisymm
      · by_cases hpos : 0 < μ'.rowLen 0
        · have hm : (0, μ'.rowLen 0 - 1) ∈ μ' := mem_iff_lt_rowLen.mpr (by omega)
          have hm_μ : (0, μ'.rowLen 0 - 1) ∈ μ := mem_of_mem_erase hm
          have := mem_iff_lt_rowLen.mp hm_μ
          omega
        · omega
      · by_cases hpos : 0 < μ.rowLen 0
        · have hm : (0, μ.rowLen 0 - 1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
          have hm' : (0, μ.rowLen 0 - 1) ∈ μ' :=
            mem_erase.mpr ⟨hm, fun hle ↦ by have := hle.1; omega⟩
          have := mem_iff_lt_rowLen.mp hm'
          omega
        · omega
    obtain ⟨ν, hν_le, hν_card, hν_row⟩ :=
      ih (μ := μ') (by rw [hrow0]; exact hk0) (by omega) (by omega)
    exact ⟨ν, hν_le.trans (erase_le μ c), hν_card, hν_row.trans hrow0⟩

private lemma hookSet_subset_filter (ν : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ ν) :
    ∃ H : Finset (ℕ × ℕ), H.card = ν.hookLength c ∧
      H ⊆ ν.cells.filter (fun d ↦ c.1 ≤ d.1) := by
  let embH : ℕ ↪ ℕ × ℕ := ⟨fun j ↦ (c.1, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let embV : ℕ ↪ ℕ × ℕ := ⟨fun i ↦ (i, c.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let A := (Finset.Ico c.2 (ν.rowLen c.1)).map embH
  let B := (Finset.Ico (c.1 + 1) (ν.colLen c.2)).map embV
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨j, _, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨i, hi, heq⟩
    rw [Finset.mem_Ico] at hi
    have h1 : i = c.1 := (Prod.mk.inj heq).1
    omega
  refine ⟨A ∪ B, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Nat.card_Ico,
      Nat.card_Ico, hookLength_def, armLength_def, legLength_def]
    have h1 : c.2 < ν.rowLen c.1 := mem_iff_lt_rowLen.mp hc
    have h2 : c.1 < ν.colLen c.2 := mem_iff_lt_colLen.mp hc
    omega
  · intro x hx
    rw [Finset.mem_filter, mem_cells]
    rcases Finset.mem_union.mp hx with hxA | hxB
    · rcases Finset.mem_map.mp hxA with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      exact ⟨mem_iff_lt_rowLen.mpr hj.2, le_rfl⟩
    · rcases Finset.mem_map.mp hxB with ⟨i, hi, rfl⟩
      rw [Finset.mem_Ico] at hi
      exact ⟨mem_iff_lt_colLen.mpr hi.2, le_of_lt hi.1⟩

private lemma hookLength_le_posRow_card (ν : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ ν)
    (hc1 : c.1 ≠ 0) :
    ν.hookLength c ≤ (ν.cells.filter fun d ↦ d.1 ≠ 0).card := by
  obtain ⟨H, hcard, hsub⟩ := hookSet_subset_filter ν hc
  rw [← hcard]
  refine Finset.card_le_card (hsub.trans fun d hd ↦ ?_)
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, by omega⟩

private lemma prod_range_sub_eq_factorial :
    ∀ L : ℕ, (∏ t ∈ Finset.range L, (L - t)) = L.factorial
  | 0 => by simp
  | L + 1 => by
    rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm, Nat.factorial_succ]
    congr 1
    refine (Finset.prod_congr rfl fun t _ ↦ ?_).trans (prod_range_sub_eq_factorial L)
    omega

private lemma factorial_mul_pow_le_add_factorial (a : ℕ) :
    ∀ L : ℕ, (a.factorial : ℝ) * (a : ℝ) ^ L ≤ ((a + L).factorial : ℝ)
  | 0 => by simp
  | L + 1 => by
    rw [pow_succ, ← mul_assoc, ← add_assoc, Nat.factorial_succ, Nat.cast_mul]
    have hih := factorial_mul_pow_le_add_factorial a L
    have hle : (a : ℝ) ≤ ((a + L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ a + L + 1)
    calc (a.factorial : ℝ) * (a : ℝ) ^ L * (a : ℝ)
        ≤ ((a + L).factorial : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_right hih (by positivity)
      _ ≤ ((a + L).factorial : ℝ) * ((a + L + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((a + L + 1 : ℕ) : ℝ) * ((a + L).factorial : ℝ) := mul_comm _ _

/-- Elementary Stirling-type lower bound $((m : \mathbb{R}) / 3)^m \le m!$ for every
$m \in \mathbb{N}$. -/
theorem pow_div_three_le_factorial (m : ℕ) :
    ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) m) (m + 1)
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ ∑ i ∈ Finset.range (m + 1),
      (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hexp_lt : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    rw [← mul_one (m : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hdiv_le : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (3 : ℝ) ^ m :=
    (hterm.trans hsum).trans hexp_lt
  rw [div_pow]
  have hmul := ((div_le_iff₀ hfac_pos).mp hdiv_le).trans_eq (mul_comm _ _)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)).mpr hmul

/-- **Shallow-Diagram Tableau Lower Bound**: if $\nu$ has $m = |\nu|$ cells, depth
$k = m - \nu_0 \ge 1$, and $4 k \le m$, then $f^\nu \ge (m / (4k))^k$. -/
theorem standardCount_ge_pow_of_sub_rowLen_le (ν : YoungDiagram)
    (hk1 : 1 ≤ ν.card - ν.rowLen 0) (hk4 : 4 * (ν.card - ν.rowLen 0) ≤ ν.card) :
    ((ν.card : ℝ) / (4 * ((ν.card - ν.rowLen 0 : ℕ) : ℝ))) ^ (ν.card - ν.rowLen 0) ≤
      (TauCeti.standardCount ν : ℝ) := by
  set m := ν.card
  set k := m - ν.rowLen 0
  let emb0 : ℕ ↪ ℕ × ℕ := ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let R₀ := ν.cells.filter fun c ↦ c.1 = 0
  let Rpos := ν.cells.filter fun c ↦ c.1 ≠ 0
  have hR₀_eq : R₀ = (Finset.range (ν.rowLen 0)).map emb0 := by
    ext ⟨i, j⟩
    simp only [R₀, Finset.mem_filter, mem_cells, Finset.mem_map, Finset.mem_range, emb0]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨j, mem_iff_lt_rowLen.mp hmem, rfl⟩
    · rintro ⟨j', hj', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨mem_iff_lt_rowLen.mpr hj', rfl⟩
  have hrow0_le : ν.rowLen 0 ≤ m := by
    have hsub : R₀ ⊆ ν.cells := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rwa [hR₀_eq, Finset.card_map, Finset.card_range] at hc
  have hrow0_eq : ν.rowLen 0 = m - k := by omega
  have hRpos_card : Rpos.card = k := by
    have hRpos_eq : Rpos = ν.cells \ R₀ := by
      ext x; simp only [Rpos, R₀, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hRpos_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change m - R₀.card = k
    rw [hR₀_eq, Finset.card_map, Finset.card_range]
  have hprod_Rpos : ∏ c ∈ Rpos, ν.hookLength c ≤ k ^ k := by
    calc ∏ c ∈ Rpos, ν.hookLength c
        ≤ ∏ _ ∈ Rpos, k := Finset.prod_le_prod fun c hc ↦ by
          rw [Finset.mem_filter, mem_cells] at hc
          exact hRpos_card ▸ hookLength_le_posRow_card ν hc.1 hc.2
      _ = k ^ k := by simp [hRpos_card]
  have hprod_R₀ : ∏ c ∈ R₀, ν.hookLength c ≤ m ^ k * (m - 2 * k).factorial := by
    rw [hR₀_eq, Finset.prod_map, hrow0_eq]
    have hsplit_len : m - k = k + (m - 2 * k) := by omega
    rw [hsplit_len, Finset.prod_range_add]
    have hleft : ∏ j ∈ Finset.range k, ν.hookLength (emb0 j) ≤ m ^ k := by
      calc ∏ j ∈ Finset.range k, ν.hookLength (0, j)
          ≤ ∏ _ ∈ Finset.range k, m := Finset.prod_le_prod fun j hj ↦ by
            rw [Finset.mem_range] at hj
            exact hookLength_le_card (mem_iff_lt_rowLen.mpr (by omega))
        _ = m ^ k := by simp
    have hright : ∏ t ∈ Finset.range (m - 2 * k), ν.hookLength (emb0 (k + t)) =
        (m - 2 * k).factorial := by
      have hcongr : ∏ t ∈ Finset.range (m - 2 * k), ν.hookLength (0, k + t) =
          ∏ t ∈ Finset.range (m - 2 * k), ((m - 2 * k) - t) := by
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        have hnot1 : (1, k + t) ∉ ν := by
          intro hmem1
          let emb1 : ℕ ↪ ℕ × ℕ := ⟨fun y ↦ (1, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
          have hsub1 : (Finset.range (k + t + 1)).map emb1 ⊆ Rpos := by
            intro d hd
            rcases Finset.mem_map.mp hd with ⟨y, hy, rfl⟩
            rw [Finset.mem_range] at hy
            exact Finset.mem_filter.mpr
              ⟨(mem_cells _).mpr (ν.up_left_mem le_rfl (by omega) hmem1), Nat.one_ne_zero⟩
          have hc1 := Finset.card_le_card hsub1
          rw [Finset.card_map, Finset.card_range, hRpos_card] at hc1
          omega
        have hcol_le : ν.colLen (k + t) ≤ 1 := not_lt.mp (mt mem_iff_lt_colLen.mpr hnot1)
        have hmem0 : (0, k + t) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
        have hcol_pos : 0 < ν.colLen (k + t) := mem_iff_lt_colLen.mp hmem0
        rw [hookLength_def, armLength_def, legLength_def]
        dsimp only
        rw [hrow0_eq]
        omega
      exact hcongr.trans (prod_range_sub_eq_factorial (m - 2 * k))
    rw [hright]
    exact Nat.mul_le_mul_right _ hleft
  have hprod_all : ∏ c ∈ ν.cells, ν.hookLength c ≤ k ^ k * m ^ k * (m - 2 * k).factorial := by
    rw [← Finset.prod_filter_mul_prod_filter_not ν.cells (fun c ↦ c.1 = 0)]
    calc (∏ c ∈ R₀, ν.hookLength c) * (∏ c ∈ Rpos, ν.hookLength c)
        ≤ (m ^ k * (m - 2 * k).factorial) * k ^ k := Nat.mul_le_mul hprod_R₀ hprod_Rpos
      _ = k ^ k * m ^ k * (m - 2 * k).factorial := by ring
  have hhlf := TauCeti.standardCount_mul_prod_hookLength ν
  change TauCeti.standardCount ν * ∏ c ∈ ν.cells, ν.hookLength c = m.factorial at hhlf
  have hfac_pos : (0 : ℝ) < ((m - 2 * k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_low : ((m - 2 * k).factorial : ℝ) * ((m : ℝ) / 2) ^ (2 * k) ≤ (m.factorial : ℝ) := by
    have h1 := factorial_mul_pow_le_add_factorial (m - 2 * k) (2 * k)
    rw [show m - 2 * k + 2 * k = m by omega] at h1
    have hhalf : (m : ℝ) / 2 ≤ ((m - 2 * k : ℕ) : ℝ) := by
      have : m ≤ 2 * (m - 2 * k) := by omega
      have hcast : (m : ℝ) ≤ 2 * ((m - 2 * k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpow : ((m : ℝ) / 2) ^ (2 * k) ≤ ((m - 2 * k : ℕ) : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) (by norm_num)) hhalf (2 * k)
    exact (mul_le_mul_of_nonneg_left hpow hfac_pos.le).trans h1
  have hprod_R : (∏ c ∈ ν.cells, ν.hookLength c : ℕ) ≤
      ((k ^ k * m ^ k * (m - 2 * k).factorial : ℕ) : ℝ) := by exact_mod_cast hprod_all
  have hineq : ((m - 2 * k).factorial : ℝ) * ((m : ℝ) / 2) ^ (2 * k) ≤
      (TauCeti.standardCount ν : ℝ) *
        ((k : ℝ) ^ k * (m : ℝ) ^ k * ((m - 2 * k).factorial : ℝ)) := by
    calc ((m - 2 * k).factorial : ℝ) * ((m : ℝ) / 2) ^ (2 * k)
        ≤ (m.factorial : ℝ) := hfac_low
      _ = (TauCeti.standardCount ν : ℝ) * ((∏ c ∈ ν.cells, ν.hookLength c : ℕ) : ℝ) := by
          exact_mod_cast hhlf.symm
      _ ≤ (TauCeti.standardCount ν : ℝ) *
            ((k ^ k * m ^ k * (m - 2 * k).factorial : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_R (Nat.cast_nonneg _)
      _ = (TauCeti.standardCount ν : ℝ) *
            ((k : ℝ) ^ k * (m : ℝ) ^ k * ((m - 2 * k).factorial : ℝ)) := by push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ k * (m : ℝ) ^ k * ((m - 2 * k).factorial : ℝ) :=
    mul_pos (mul_pos (pow_pos hk_pos k) (pow_pos hm_pos k)) hfac_pos
  have hkey : ((m : ℝ) / (4 * (k : ℝ))) ^ k *
      ((k : ℝ) ^ k * (m : ℝ) ^ k * ((m - 2 * k).factorial : ℝ)) =
      ((m - 2 * k).factorial : ℝ) * ((m : ℝ) / 2) ^ (2 * k) := by
    have h4 : ((m : ℝ) / (4 * (k : ℝ))) * (k : ℝ) * (m : ℝ) = ((m : ℝ) / 2) ^ 2 := by
      field_simp; ring
    calc ((m : ℝ) / (4 * (k : ℝ))) ^ k *
          ((k : ℝ) ^ k * (m : ℝ) ^ k * ((m - 2 * k).factorial : ℝ))
        = ((m - 2 * k).factorial : ℝ) *
            (((m : ℝ) / (4 * (k : ℝ))) * (k : ℝ) * (m : ℝ)) ^ k := by
          rw [mul_pow, mul_pow]; ring
      _ = ((m - 2 * k).factorial : ℝ) * ((m : ℝ) / 2) ^ (2 * k) := by
          rw [h4, ← pow_mul, mul_comm 2 k]
  exact le_of_mul_le_mul_right (hkey.trans_le hineq) hden_pos

/-- **Small-Edge Tableau Lower Bound**: if $12 \mu_0 \le |\mu|$ and $12 \mu'_0 \le |\mu|$, then
$2^{|\mu|} \le f^\mu$. -/
theorem standardCount_ge_two_pow_of_small_edges (D : YoungDiagram)
    (hr : 12 * D.rowLen 0 ≤ D.card) (hc : 12 * D.colLen 0 ≤ D.card) :
    (2 : ℝ) ^ D.card ≤ (TauCeti.standardCount D : ℝ) := by
  set n := D.card
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, pow_zero]
    exact_mod_cast TauCeti.standardCount_pos D
  · have hcell : ∀ c ∈ D.cells, (D.hookLength c : ℝ) ≤ (n : ℝ) / 6 := by
      intro c hc_mem
      have hc' : c ∈ D := (mem_cells _).mp hc_mem
      have h1 : c.2 < D.rowLen c.1 := mem_iff_lt_rowLen.mp hc'
      have h2 : c.1 < D.colLen c.2 := mem_iff_lt_colLen.mp hc'
      have hr0 : D.rowLen c.1 ≤ D.rowLen 0 := D.rowLen_anti 0 c.1 (Nat.zero_le _)
      have hc0 : D.colLen c.2 ≤ D.colLen 0 := D.colLen_anti 0 c.2 (Nat.zero_le _)
      have hhook : D.hookLength c ≤ D.rowLen 0 + D.colLen 0 := by
        rw [hookLength_def, armLength_def, legLength_def]
        omega
      have hhook12 : 12 * D.hookLength c ≤ 2 * n := by omega
      have hcast : 12 * (D.hookLength c : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hhook12
      linarith
    have hprod_le : ((∏ c ∈ D.cells, D.hookLength c : ℕ) : ℝ) ≤ ((n : ℝ) / 6) ^ n := by
      rw [Nat.cast_prod]
      calc ∏ c ∈ D.cells, (D.hookLength c : ℝ)
          ≤ ∏ _ ∈ D.cells, ((n : ℝ) / 6) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hcell
        _ = ((n : ℝ) / 6) ^ n := by rw [Finset.prod_const]
    have hhlf := TauCeti.standardCount_mul_prod_hookLength D
    change TauCeti.standardCount D * ∏ c ∈ D.cells, D.hookLength c = n.factorial at hhlf
    have hlow := pow_div_three_le_factorial n
    have hineq : (2 : ℝ) ^ n * ((n : ℝ) / 6) ^ n ≤
        (TauCeti.standardCount D : ℝ) * ((n : ℝ) / 6) ^ n := by
      calc (2 : ℝ) ^ n * ((n : ℝ) / 6) ^ n
          = ((n : ℝ) / 3) ^ n := by rw [← mul_pow]; congr 1; ring
        _ ≤ (n.factorial : ℝ) := hlow
        _ = (TauCeti.standardCount D : ℝ) * ((∏ c ∈ D.cells, D.hookLength c : ℕ) : ℝ) := by
            exact_mod_cast hhlf.symm
        _ ≤ (TauCeti.standardCount D : ℝ) * ((n : ℝ) / 6) ^ n :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
    exact le_of_mul_le_mul_right hineq (by positivity)

/-- **Durfee-Square Tableau Lower Bound**: for every Young diagram $D$ of Durfee rank $d$,
$((d : \mathbb{R}) / 6)^{d^2} \le f^D$. -/
theorem standardCount_ge_of_durfee (D : YoungDiagram) :
    ((D.durfee : ℝ) / 6) ^ (D.durfee ^ 2) ≤ (TauCeti.standardCount D : ℝ) := by
  set d := D.durfee
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rw [hd0]
    norm_num
    exact_mod_cast TauCeti.standardCount_pos D
  · let sq : YoungDiagram :=
      { cells := Finset.range d ×ˢ Finset.range d
        isLowerSet := fun a b hba ha ↦ by
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha ⊢
          exact ⟨lt_of_le_of_lt hba.1 ha.1, lt_of_le_of_lt hba.2 ha.2⟩ }
    have hsq_le : sq ≤ D := fun c hc ↦ by
      change c ∈ Finset.range d ×ˢ Finset.range d at hc
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
      have hdd : (d - 1, d - 1) ∈ D := lt_durfee_iff.mp (by omega)
      exact D.up_left_mem (by omega) (by omega) hdd
    have hsq_card : sq.card = d ^ 2 := by
      simp [YoungDiagram.card, sq]
      ring
    have hcell : ∀ c ∈ sq.cells, (sq.hookLength c : ℝ) ≤ 2 * (d : ℝ) := by
      intro c hc
      have hrow : sq.rowLen c.1 ≤ d := by
        by_cases hp : 0 < sq.rowLen c.1
        · have hm : (c.1, sq.rowLen c.1 - 1) ∈ sq := mem_iff_lt_rowLen.mpr (by omega)
          change (c.1, sq.rowLen c.1 - 1) ∈ Finset.range d ×ˢ Finset.range d at hm
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hm
          omega
        · omega
      have hcol : sq.colLen c.2 ≤ d := by
        by_cases hp : 0 < sq.colLen c.2
        · have hm : (sq.colLen c.2 - 1, c.2) ∈ sq := mem_iff_lt_colLen.mpr (by omega)
          change (sq.colLen c.2 - 1, c.2) ∈ Finset.range d ×ˢ Finset.range d at hm
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hm
          omega
        · omega
      have hc' : c ∈ sq := (mem_cells _).mp hc
      have h1 : c.2 < sq.rowLen c.1 := mem_iff_lt_rowLen.mp hc'
      have h2 : c.1 < sq.colLen c.2 := mem_iff_lt_colLen.mp hc'
      have hhook : sq.hookLength c ≤ 2 * d := by
        rw [hookLength_def, armLength_def, legLength_def]
        omega
      exact_mod_cast hhook
    have hprod_le : ((∏ c ∈ sq.cells, sq.hookLength c : ℕ) : ℝ) ≤ (2 * (d : ℝ)) ^ (d ^ 2) := by
      rw [Nat.cast_prod]
      calc ∏ c ∈ sq.cells, (sq.hookLength c : ℝ)
          ≤ ∏ _ ∈ sq.cells, (2 * (d : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hcell
        _ = (2 * (d : ℝ)) ^ (d ^ 2) := by
            rw [Finset.prod_const, ← hsq_card]
    have hhlf := TauCeti.standardCount_mul_prod_hookLength sq
    rw [hsq_card] at hhlf
    have hlow := pow_div_three_le_factorial (d ^ 2)
    have hineq : ((d : ℝ) / 6) ^ (d ^ 2) * (2 * (d : ℝ)) ^ (d ^ 2) ≤
        (TauCeti.standardCount sq : ℝ) * (2 * (d : ℝ)) ^ (d ^ 2) := by
      calc ((d : ℝ) / 6) ^ (d ^ 2) * (2 * (d : ℝ)) ^ (d ^ 2)
          = (((d ^ 2 : ℕ) : ℝ) / 3) ^ (d ^ 2) := by
            rw [← mul_pow]; congr 1; push_cast; ring
        _ ≤ ((d ^ 2).factorial : ℝ) := hlow
        _ = (TauCeti.standardCount sq : ℝ) * ((∏ c ∈ sq.cells, sq.hookLength c : ℕ) : ℝ) := by
            exact_mod_cast hhlf.symm
        _ ≤ (TauCeti.standardCount sq : ℝ) * (2 * (d : ℝ)) ^ (d ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hsq_bound := le_of_mul_le_mul_right hineq (by positivity)
    exact hsq_bound.trans (Nat.cast_le.mpr (standardCount_mono hsq_le))

private lemma prod_Ico_sub_eq_factorial (i : ℕ) :
    ∀ k : ℕ, ∏ j ∈ Finset.Ico (i + 1) (i + 1 + k), (j - i) = k.factorial
  | 0 => by simp
  | k + 1 => by
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega : i + 1 ≤ i + 1 + k),
      prod_Ico_sub_eq_factorial i k, show i + 1 + k - i = k + 1 by omega, Nat.factorial_succ,
      mul_comm]

/-- For any strictly decreasing sequence $g(0) > g(1) > \dots > g(m - 1)$ in $\mathbb{N}$, its
Vandermonde difference product is bounded below by the superfactorial $\prod_{r=0}^{m-1} r!$. -/
theorem prod_factorial_le_vandermonde_of_strictAnti {g : ℕ → ℕ} {m : ℕ}
    (hg : ∀ ⦃i j : ℕ⦄, i < j → j < m → g j < g i) :
    ∏ r ∈ Finset.range m, r.factorial ≤
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.Ico (i + 1) m, (g i - g j) := by
  have hdiff : ∀ {i j : ℕ}, i ≤ j → j < m → j - i ≤ g i - g j := by
    intro i j hij hjm
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, (Nat.add_sub_of_le hij).symm⟩
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc] at hjm ⊢
      have h1 := ih (by omega) (by omega)
      have h2 : g (i + d + 1) < g (i + d) := hg (by omega) hjm
      have h3 : g (i + d) ≤ g i := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        · exact (hg (by omega) (by omega)).le
      omega
  have heq : ∏ r ∈ Finset.range m, r.factorial =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.Ico (i + 1) m, (j - i) := by
    rw [← Finset.prod_range_reflect (fun r ↦ r.factorial) m]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hm_eq : m = i + 1 + (m - 1 - i) := by omega
    conv_rhs => rw [hm_eq]
    exact (prod_Ico_sub_eq_factorial i (m - 1 - i)).symm
  rw [heq]
  exact Finset.prod_le_prod fun i _ ↦ Finset.prod_le_prod fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    exact hdiff (by omega) hj.2

/-- Superfactorial pairing inequality:
$(m!)^m \le \left(\prod_{r=0}^{m-1} r!\right)\left(\prod_{r=0}^m r!\right) (2^m)^m$. -/
theorem pow_factorial_le_prod_factorial_mul (m : ℕ) :
    m.factorial ^ m ≤
      (∏ r ∈ Finset.range m, r.factorial) * (∏ r ∈ Finset.range (m + 1), r.factorial) *
        (2 ^ m) ^ m := by
  rw [Finset.prod_range_succ', Nat.factorial_zero, mul_one,
    ← Finset.prod_range_reflect (fun r ↦ r.factorial) m, ← Finset.prod_mul_distrib]
  have hpow : (2 ^ m) ^ m = ∏ _ ∈ Finset.range m, 2 ^ m := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  calc m.factorial ^ m
      = ∏ _ ∈ Finset.range m, m.factorial := by simp
    _ ≤ ∏ k ∈ Finset.range m,
          (m - 1 - k).factorial * (k + 1).factorial * 2 ^ m := by
      refine Finset.prod_le_prod fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hch_le : m.choose (k + 1) ≤ 2 ^ m := by
        rw [← Nat.sum_range_choose m]
        exact Finset.single_le_sum (f := fun j ↦ m.choose j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have hid := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m)
      have hsub : m - (k + 1) = m - 1 - k := by omega
      rw [hsub] at hid
      calc m.factorial
          = m.choose (k + 1) * (k + 1).factorial * (m - 1 - k).factorial := hid.symm
        _ = (m - 1 - k).factorial * (k + 1).factorial * m.choose (k + 1) := by ring
        _ ≤ (m - 1 - k).factorial * (k + 1).factorial * 2 ^ m := Nat.mul_le_mul_left _ hch_le

private lemma two_mul_add_one_le_two_pow_succ : ∀ b : ℕ, 2 * b + 1 ≤ 2 ^ (b + 1)
  | 0 => by decide
  | b + 1 => by
    have hih := two_mul_add_one_le_two_pow_succ b
    have hp : 2 ≤ 2 ^ (b + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by ring
      _ ≤ 2 ^ (b + 1) + 2 ^ (b + 1) := Nat.add_le_add hih hp
      _ = 2 ^ (b + 2) := by ring

private lemma choose_mono_half_aux {m u s : ℕ} (hus : u ≤ s) (hsm : 2 * s ≤ m) :
    m.choose u ≤ m.choose s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = u + d := ⟨s - u, (Nat.add_sub_of_le hus).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have hrec := Nat.choose_succ_right_eq m (u + d)
    have hle : u + d + 1 ≤ m - (u + d) := by omega
    have hmul : m.choose (u + d) * (u + d + 1) ≤ m.choose (u + d + 1) * (u + d + 1) :=
      (Nat.mul_le_mul_left _ hle).trans_eq hrec.symm
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Central binomial lower bound: $2^{b - 1} \le \binom{2b}{b}$ for every $b \in \mathbb{N}$. -/
theorem two_pow_sub_one_le_two_mul_choose (b : ℕ) :
    2 ^ (b - 1) ≤ (2 * b).choose b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp
  · have hmax : ∀ i ∈ Finset.range (2 * b + 1), (2 * b).choose i ≤ (2 * b).choose b := by
      intro i hi
      rw [Finset.mem_range] at hi
      rcases le_or_gt i b with hib | hbi
      · exact choose_mono_half_aux hib le_rfl
      · rw [← Nat.choose_symm (by omega : i ≤ 2 * b)]
        exact choose_mono_half_aux (by omega) le_rfl
    have hsum : 2 ^ (2 * b) ≤ (2 * b + 1) * (2 * b).choose b := by
      rw [← Nat.sum_range_choose (2 * b)]
      refine (Finset.sum_le_sum hmax).trans ?_
      simp
    have hmul : 2 ^ (b + 1) * 2 ^ (b - 1) ≤ 2 ^ (b + 1) * (2 * b).choose b := by
      calc 2 ^ (b + 1) * 2 ^ (b - 1)
          = 2 ^ ((b + 1) + (b - 1)) := (pow_add 2 (b + 1) (b - 1)).symm
        _ = 2 ^ (2 * b) := by congr 1; omega
        _ ≤ (2 * b + 1) * (2 * b).choose b := hsum
        _ ≤ 2 ^ (b + 1) * (2 * b).choose b :=
            Nat.mul_le_mul_right _ (two_mul_add_one_le_two_pow_succ b)
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end YoungDiagram
