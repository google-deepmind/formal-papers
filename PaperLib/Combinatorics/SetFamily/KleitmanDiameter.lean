module

public import Mathlib.InformationTheory.Hamming

import PaperLib.Combinatorics.SetFamily.CrossIntersectingSum
import PaperLib.Combinatorics.SetFamily.HiltonMilner
import PaperLib.Combinatorics.SetFamily.Katona
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Kleitman's Isodiametric Inequality and Frankl's Stability Theorem

Proves Kleitman's 1966 isodiametric inequality on `{0, 1}^d` and Frankl's 2017 stability theorem in
both binary-vector (`ι → Bool`, `hammingDist`) and finite-subset (`Finset ι`, `symmDiff`) forms:
1. `Finset.hammingBall`, `Finset.kleitmanBallBound`, `Finset.kleitmanOddBall`, and
   `Finset.IsContainedInKleitmanConfig` with cardinalities, diameters, and symmetries.
2. Kleitman's Isodiametric Theorem (`Finset.card_le_kleitmanBallBound_of_hammingDist_le`,
   `Finset.card_le_kleitmanBallBound_of_card_symmDiff_le`) via down-compression and Katona's
   `t`-intersection theorem.
3. Frankl's Stability Theorem (`Finset.card_le_kleitmanStability_even`,
   `Finset.card_le_kleitmanStability_odd`, and contrapositive containment corollaries) via
   induction on `∑ X ∈ ℱ, #X`.
4. Parametric attainment (`Finset.exists_hammingDist_le_card_eq_kleitmanBallBound`,
   `Finset.exists_kleitmanStability_even_attains_bound`,
   `Finset.exists_kleitmanStability_odd_attains_bound`) and `Fin 3`/`Fin 4`/`Fin 5` witnesses.

## References

* Xinbu Cheng, Meiqin Wang, Zixiang Xu, Chi Hoi Yip, *Exact values and improved bounds on
  $k$-neighborly families of boxes*, arXiv:2301.06485 (2023) (source licensed under CC BY 4.0).
-/

public section
open scoped FinsetFamily
namespace Finset

/-! ### 1. Hamming balls, Kleitman odd balls, and configuration invariance -/

section BallsAndConfigs

private lemma card_filter_lt_finset {U : Type*} [Fintype U] (t : ℕ) :
    #({S : Finset U | #S < t} : Finset (Finset U)) = ∑ i ∈ range t, (Fintype.card U).choose i := by
  classical
  have hdec : ({S : Finset U | #S < t} : Finset (Finset U)) =
      (range t).biUnion fun i ↦ (univ : Finset U).powersetCard i := by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨#S, h, rfl⟩, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
  rw [hdec, card_biUnion]
  · exact sum_congr rfl fun i _ ↦ by rw [card_powersetCard, card_univ]
  · intro i _ j _ hij; dsimp only [Function.onFun]; exact disjoint_left.mpr fun S h1 h2 ↦
      hij ((mem_powersetCard_univ.mp h1).symm.trans (mem_powersetCard_univ.mp h2))

section HammingBallSection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed Hamming ball of radius `r` centered at `c : ι → Bool`. -/
@[expose] def hammingBall (c : ι → Bool) (r : ℕ) : Finset (ι → Bool) := {v | hammingDist c v ≤ r}
/-- Definitional unfolding of `Finset.hammingBall`. -/
theorem hammingBall_def (c : ι → Bool) (r : ℕ) :
    hammingBall c r = ({v : ι → Bool | hammingDist c v ≤ r} : Finset (ι → Bool)) := rfl
/-- Membership characterization for `Finset.hammingBall`. -/
@[simp, grind =] theorem mem_hammingBall {c v : ι → Bool} {r : ℕ} :
    v ∈ hammingBall c r ↔ hammingDist c v ≤ r := by simp [hammingBall_def]
/-- Every binary vector belongs to every closed Hamming ball centered at itself. -/
theorem self_mem_hammingBall (c : ι → Bool) (r : ℕ) : c ∈ hammingBall c r := by simp
/-- Monotonicity of `Finset.hammingBall` in the radius. -/
theorem hammingBall_mono (c : ι → Bool) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hammingBall c r₁ ⊆ hammingBall c r₂ :=
  fun _ hv ↦ mem_hammingBall.mpr ((mem_hammingBall.mp hv).trans h)
/-- Any two points in `hammingBall c r` are at Hamming distance at most `2 * r`. -/
theorem hammingDist_le_of_mem_hammingBall {c u v : ι → Bool} {r : ℕ}
    (hu : u ∈ hammingBall c r) (hv : v ∈ hammingBall c r) : hammingDist u v ≤ 2 * r := by
  rw [mem_hammingBall] at hu hv; have htri := hammingDist_triangle_left u v c; omega
/-- Exact cardinality of `Finset.hammingBall c r`. -/
theorem card_hammingBall (c : ι → Bool) (r : ℕ) :
    #(hammingBall c r) = ∑ i ∈ range (r + 1), (Fintype.card ι).choose i := by
  let toS : (ι → Bool) → Finset ι := fun v ↦ univ.filter fun i ↦ c i ≠ v i
  let fromS : Finset ι → (ι → Bool) := fun S i ↦ if i ∈ S then !(c i) else c i
  rw [show #(hammingBall c r) = #({S : Finset ι | #S < r + 1}) from card_nbij' toS fromS
    (fun _ hv ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
      Nat.lt_succ_of_le (mem_hammingBall.mp (mem_coe.mp hv))⟩))
    (fun S hS ↦ by
      rw [mem_coe, mem_filter] at hS; rw [mem_coe, mem_hammingBall, hammingDist]
      have hfil : (univ.filter fun i : ι ↦ c i ≠ fromS S i) = S := by
        ext i; simp only [mem_filter, mem_univ, true_and, fromS]; by_cases hi : i ∈ S <;> simp [hi]
      simpa [hfil] using Nat.le_of_lt_succ hS.2)
    (fun v _ ↦ funext fun i ↦ by
      dsimp only [toS, fromS]; by_cases hci : c i = v i; · simp [hci]
      · simp only [mem_filter, mem_univ, true_and, hci, ne_eq, not_false_eq_true, ↓reduceIte]
        cases hc : c i <;> cases hv : v i <;> simp_all)
    (fun S _ ↦ by
      ext i; simp only [toS, fromS, mem_filter, mem_univ, true_and]
      by_cases hi : i ∈ S <;> simp [hi]), card_filter_lt_finset]
end HammingBallSection

/-- Kleitman's isodiametric bound for diameter-`k` subsets of `{0, 1}^d`. -/
@[expose] def kleitmanBallBound (d k : ℕ) : ℕ :=
  if Even k then ∑ i ∈ range (k / 2 + 1), d.choose i
  else 2 * ∑ i ∈ range (k / 2 + 1), (d - 1).choose i
/-- Definitional unfolding of `Finset.kleitmanBallBound`. -/
theorem kleitmanBallBound_def (d k : ℕ) : kleitmanBallBound d k =
    if Even k then ∑ i ∈ range (k / 2 + 1), d.choose i
    else 2 * ∑ i ∈ range (k / 2 + 1), (d - 1).choose i := rfl
/-- Evaluation of `Finset.kleitmanBallBound` when `k` is even. -/
theorem kleitmanBallBound_of_even {d k : ℕ} (hk : Even k) :
    kleitmanBallBound d k = ∑ i ∈ range (k / 2 + 1), d.choose i := by
  rw [kleitmanBallBound_def, ite_eq_left hk]
/-- Evaluation of `Finset.kleitmanBallBound` when `k` is odd. -/
theorem kleitmanBallBound_of_odd {d k : ℕ} (hk : Odd k) :
    kleitmanBallBound d k = 2 * ∑ i ∈ range (k / 2 + 1), (d - 1).choose i := by
  rw [kleitmanBallBound_def, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]
/-- Evaluation of `Finset.kleitmanBallBound` at `k = 2 * t`. -/
theorem kleitmanBallBound_two_mul (d t : ℕ) :
    kleitmanBallBound d (2 * t) = ∑ i ∈ range (t + 1), d.choose i := by
  rw [kleitmanBallBound_of_even (even_two_mul t), Nat.mul_div_right t (by omega)]
/-- Evaluation of `Finset.kleitmanBallBound` at `k = 2 * t + 1`. -/
theorem kleitmanBallBound_two_mul_add_one (d t : ℕ) :
    kleitmanBallBound d (2 * t + 1) = 2 * ∑ i ∈ range (t + 1), (d - 1).choose i := by
  rw [kleitmanBallBound_of_odd ⟨t, rfl⟩, show (2 * t + 1) / 2 = t by omega]

section OddBallAndConfig
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Kleitman odd-diameter cylinder around `c : ι → Bool` with free axis `i₀` and radius `r`. -/
@[expose] def kleitmanOddBall (c : ι → Bool) (i₀ : ι) (r : ℕ) : Finset (ι → Bool) :=
  {v | #{i ∈ univ.erase i₀ | c i ≠ v i} ≤ r}
/-- Definitional unfolding of `Finset.kleitmanOddBall`. -/
theorem kleitmanOddBall_def (c : ι → Bool) (i₀ : ι) (r : ℕ) : kleitmanOddBall c i₀ r =
    ({v : ι → Bool | #{i ∈ univ.erase i₀ | c i ≠ v i} ≤ r} : Finset (ι → Bool)) := rfl
/-- Membership characterization for `Finset.kleitmanOddBall`. -/
@[simp, grind =] theorem mem_kleitmanOddBall {c v : ι → Bool} {i₀ : ι} {r : ℕ} :
    v ∈ kleitmanOddBall c i₀ r ↔ #{i ∈ univ.erase i₀ | c i ≠ v i} ≤ r := by
  simp [kleitmanOddBall_def]
/-- The center `c` belongs to `kleitmanOddBall c i₀ r`. -/
theorem self_mem_kleitmanOddBall (c : ι → Bool) (i₀ : ι) (r : ℕ) :
    c ∈ kleitmanOddBall c i₀ r := by simp
/-- Monotonicity of `Finset.kleitmanOddBall` in the radius. -/
theorem kleitmanOddBall_mono (c : ι → Bool) (i₀ : ι) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    kleitmanOddBall c i₀ r₁ ⊆ kleitmanOddBall c i₀ r₂ :=
  fun _ hv ↦ mem_kleitmanOddBall.mpr ((mem_kleitmanOddBall.mp hv).trans h)
/-- Any two points in `kleitmanOddBall c i₀ r` are at Hamming distance at most `2 * r + 1`. -/
theorem hammingDist_le_of_mem_kleitmanOddBall {c u v : ι → Bool} {i₀ : ι} {r : ℕ}
    (hu : u ∈ kleitmanOddBall c i₀ r) (hv : v ∈ kleitmanOddBall c i₀ r) :
    hammingDist u v ≤ 2 * r + 1 := by
  rw [mem_kleitmanOddBall] at hu hv
  have h1 : hammingDist u v ≤
      #(insert i₀ ({i ∈ univ.erase i₀ | c i ≠ u i} ∪ {i ∈ univ.erase i₀ | c i ≠ v i})) :=
    card_le_card fun i hi ↦ by
      have hne := (mem_filter.mp hi).2; by_cases hi₀ : i = i₀; · exact hi₀ ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_union.mpr ?_); by_cases hcu : c i = u i
        · exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hi₀, mem_univ i⟩, fun h ↦ hne (hcu ▸ h)⟩)
        · exact Or.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨hi₀, mem_univ i⟩, hcu⟩)
  have h2 := card_insert_le i₀ ({i ∈ univ.erase i₀ | c i ≠ u i} ∪ {i ∈ univ.erase i₀ | c i ≠ v i})
  have h3 := card_union_le {i ∈ univ.erase i₀ | c i ≠ u i} {i ∈ univ.erase i₀ | c i ≠ v i}; omega

/-- Exact cardinality of `Finset.kleitmanOddBall c i₀ r`. -/
theorem card_kleitmanOddBall (c : ι → Bool) (i₀ : ι) (r : ℕ) :
    #(kleitmanOddBall c i₀ r) = 2 * ∑ i ∈ range (r + 1), (Fintype.card ι - 1).choose i := by
  let ι' := {i : ι // i ≠ i₀}; let c' : ι' → Bool := fun j ↦ c j.val
  have hdist (v : ι → Bool) :
      hammingDist c' (fun j : ι' ↦ v j.val) = #{i ∈ univ.erase i₀ | c i ≠ v i} :=
    card_nbij (fun j : ι' ↦ j.val) (fun j hj ↦ by
        rw [mem_coe, mem_filter] at hj ⊢; exact ⟨mem_erase.mpr ⟨j.property, mem_univ _⟩, hj.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ by
        rw [mem_coe, mem_filter] at hi
        exact ⟨⟨i, (mem_erase.mp hi.1).1⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hi.2⟩), rfl⟩)
  rw [show #(kleitmanOddBall c i₀ r) = #((univ : Finset Bool) ×ˢ hammingBall c' r) from
    card_nbij' (fun v ↦ (v i₀, fun j : ι' ↦ v j.val))
      (fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
      (fun v hv ↦ mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_hammingBall.mpr
        ((hdist v).trans_le (mem_kleitmanOddBall.mp (mem_coe.mp hv)))⟩))
      (fun p hp ↦ by
        rw [mem_coe, mem_product, mem_hammingBall] at hp; rw [mem_coe, mem_kleitmanOddBall]
        have h' := hdist (fun i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
        rw [show (fun j : ι' ↦ if h : j.val = i₀ then p.1 else p.2 ⟨j.val, h⟩) = p.2 from
          funext fun j ↦ by simp [j.property]] at h'; exact h'.symm.trans_le hp.2)
      (fun v _ ↦ by funext i; by_cases hi : i = i₀ <;> simp [hi])
      (fun p _ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.property])),
    card_product, card_univ, Fintype.card_bool, card_hammingBall,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- A code `A : Finset (ι → Bool)` is contained in a Kleitman configuration for diameter `k`. -/
@[expose] def IsContainedInKleitmanConfig (k : ℕ) (A : Finset (ι → Bool)) : Prop :=
  if Even k then ∃ c : ι → Bool, A ⊆ hammingBall c (k / 2)
  else ∃ (c : ι → Bool) (i₀ : ι), A ⊆ kleitmanOddBall c i₀ (k / 2)
/-- Definitional unfolding of `Finset.IsContainedInKleitmanConfig`. -/
theorem isContainedInKleitmanConfig_def (k : ℕ) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig k A = (if Even k then ∃ c : ι → Bool, A ⊆ hammingBall c (k / 2)
      else ∃ (c : ι → Bool) (i₀ : ι), A ⊆ kleitmanOddBall c i₀ (k / 2)) := rfl
/-- Characterization of `Finset.IsContainedInKleitmanConfig` when `k` is even. -/
theorem isContainedInKleitmanConfig_of_even {k : ℕ} (hk : Even k) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig k A ↔ ∃ c : ι → Bool, A ⊆ hammingBall c (k / 2) := by
  rw [isContainedInKleitmanConfig_def, ite_eq_left hk]
/-- Characterization of `Finset.IsContainedInKleitmanConfig` when `k` is odd. -/
theorem isContainedInKleitmanConfig_of_odd {k : ℕ} (hk : Odd k) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig k A ↔
      ∃ (c : ι → Bool) (i₀ : ι), A ⊆ kleitmanOddBall c i₀ (k / 2) := by
  rw [isContainedInKleitmanConfig_def, ite_eq_right (Nat.not_even_iff_odd.mpr hk)]
/-- Characterization of `Finset.IsContainedInKleitmanConfig` at `k = 2 * t`. -/
theorem isContainedInKleitmanConfig_two_mul (t : ℕ) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig (2 * t) A ↔ ∃ c : ι → Bool, A ⊆ hammingBall c t := by
  rw [isContainedInKleitmanConfig_of_even (even_two_mul t), Nat.mul_div_right t (by omega)]
/-- Characterization of `Finset.IsContainedInKleitmanConfig` at `k = 2 * t + 1`. -/
theorem isContainedInKleitmanConfig_two_mul_add_one (t : ℕ) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig (2 * t + 1) A ↔
      ∃ (c : ι → Bool) (i₀ : ι), A ⊆ kleitmanOddBall c i₀ t := by
  rw [isContainedInKleitmanConfig_of_odd ⟨t, rfl⟩, show (2 * t + 1) / 2 = t by omega]
/-- Every Hamming ball `hammingBall c t` is a Kleitman configuration for diameter `2 * t`. -/
theorem isContainedInKleitmanConfig_hammingBall (c : ι → Bool) (t : ℕ) :
    IsContainedInKleitmanConfig (2 * t) (hammingBall c t) :=
  (isContainedInKleitmanConfig_two_mul t _).mpr ⟨c, Subset.rfl⟩
/-- Every `kleitmanOddBall c i₀ t` is a Kleitman configuration for diameter `2 * t + 1`. -/
theorem isContainedInKleitmanConfig_kleitmanOddBall (c : ι → Bool) (i₀ : ι) (t : ℕ) :
    IsContainedInKleitmanConfig (2 * t + 1) (kleitmanOddBall c i₀ t) :=
  (isContainedInKleitmanConfig_two_mul_add_one t _).mpr ⟨c, i₀, Subset.rfl⟩
end OddBallAndConfig

section ConfigSymmetry
private lemma hammingDist_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (u v : ι₁ → Bool) :
    hammingDist (u ∘ e.symm) (v ∘ e.symm) = hammingDist u v :=
  card_nbij (fun j : ι₂ ↦ e.symm j)
    (fun _ hj ↦ by rw [mem_coe, mem_filter] at hj ⊢; exact ⟨mem_univ _, hj.2⟩)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun i hi ↦ by
      rw [mem_coe, mem_filter] at hi
      exact ⟨e i, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simpa using hi.2⟩),
        e.symm_apply_apply i⟩)
/-- Invariance of `Finset.IsContainedInKleitmanConfig` under coordinate bijections `e : ι₁ ≃ ι₂`. -/
theorem isContainedInKleitmanConfig_map_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (k : ℕ) (A : Finset (ι₁ → Bool)) :
    IsContainedInKleitmanConfig k (A.map (Equiv.arrowCongr e (Equiv.refl Bool)).toEmbedding) ↔
      IsContainedInKleitmanConfig k A := by
  have hodd (c v : ι₁ → Bool) (i₀ : ι₁) :
      #{j ∈ univ.erase (e i₀) | c (e.symm j) ≠ v (e.symm j)} = #{i ∈ univ.erase i₀ | c i ≠ v i} :=
    card_nbij (fun j : ι₂ ↦ e.symm j)
      (fun _ hj ↦ by rw [mem_coe, mem_filter, mem_erase] at hj ⊢
                     exact ⟨⟨fun h ↦ hj.1.1 (e.symm_apply_eq.mp h), mem_univ _⟩, hj.2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun i hi ↦ by
        rw [mem_coe, mem_filter, mem_erase] at hi; exact ⟨e i, mem_coe.mpr (mem_filter.mpr
          ⟨mem_erase.mpr ⟨fun h ↦ hi.1.1 (e.injective h), mem_univ _⟩, by simpa using hi.2⟩),
          e.symm_apply_apply i⟩)
  rcases Nat.even_or_odd k with hk | hk
  · rw [isContainedInKleitmanConfig_of_even hk, isContainedInKleitmanConfig_of_even hk]; constructor
    · rintro ⟨c', hc'⟩; refine ⟨c' ∘ e, fun v hv ↦ mem_hammingBall.mpr ?_⟩
      have hEq : hammingDist (c' ∘ e) v =
          hammingDist c' ((Equiv.arrowCongr e (Equiv.refl Bool)).toEmbedding v) := by
        rw [← hammingDist_comp_equiv e (c' ∘ e) v, show (c' ∘ e) ∘ e.symm = c' from
          funext fun j ↦ by simp]; rfl
      exact hEq.trans_le (mem_hammingBall.mp (hc' (mem_map_of_mem _ hv)))
    · rintro ⟨c, hc⟩; refine ⟨c ∘ e.symm, fun w hw ↦ ?_⟩; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
      exact mem_hammingBall.mpr
        ((hammingDist_comp_equiv e c v).trans_le (mem_hammingBall.mp (hc hv)))
  · rw [isContainedInKleitmanConfig_of_odd hk, isContainedInKleitmanConfig_of_odd hk]; constructor
    · rintro ⟨c', j₀, hc'⟩; refine ⟨c' ∘ e, e.symm j₀, fun v hv ↦ mem_kleitmanOddBall.mpr ?_⟩
      have hcnt := hodd (c' ∘ e) v (e.symm j₀)
      simp only [Function.comp_apply, e.apply_symm_apply] at hcnt
      exact hcnt.symm.trans_le (mem_kleitmanOddBall.mp (hc' (mem_map_of_mem _ hv)))
    · rintro ⟨c, i₀, hc⟩; refine ⟨c ∘ e.symm, e i₀, fun w hw ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
      exact mem_kleitmanOddBall.mpr ((hodd c v i₀).trans_le (mem_kleitmanOddBall.mp (hc hv)))
/-- Invariance of `Finset.IsContainedInKleitmanConfig` under coordinate permutations `σ`. -/
theorem isContainedInKleitmanConfig_image_comp_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (k : ℕ) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig k (A.image fun v i ↦ v (σ i)) ↔
      IsContainedInKleitmanConfig k A := by
  rw [show (A.image fun v i ↦ v (σ i)) =
      A.map (Equiv.arrowCongr σ.symm (Equiv.refl Bool)).toEmbedding by
    ext w; simp only [mem_image, mem_map, Equiv.coe_toEmbedding]; rfl]
  exact isContainedInKleitmanConfig_map_equiv σ.symm k A
private lemma xor_ne_xor_iff (a b c : Bool) : xor a c ≠ xor b c ↔ a ≠ b := by
  cases a <;> cases b <;> cases c <;> decide
private lemma xor_ne_iff (a b c : Bool) : xor a c ≠ b ↔ a ≠ xor b c := by
  cases a <;> cases b <;> cases c <;> decide
/-- Invariance of `Finset.IsContainedInKleitmanConfig` under coordinate flips `xor (v i) (s i)`. -/
theorem isContainedInKleitmanConfig_image_xor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Bool) (k : ℕ) (A : Finset (ι → Bool)) :
    IsContainedInKleitmanConfig k (A.image fun v i ↦ xor (v i) (s i)) ↔
      IsContainedInKleitmanConfig k A := by
  let flip : (ι → Bool) → (ι → Bool) := fun v i ↦ xor (v i) (s i)
  have hdist_flip (u v : ι → Bool) : hammingDist (flip u) (flip v) = hammingDist u v := by
    simp only [hammingDist, flip, ne_eq, xor_ne_xor_iff]
  have hodd_flip (c v : ι → Bool) (i₀ : ι) :
      #{i ∈ univ.erase i₀ | flip c i ≠ flip v i} = #{i ∈ univ.erase i₀ | c i ≠ v i} := by
    simp only [flip, ne_eq, xor_ne_xor_iff]
  rcases Nat.even_or_odd k with hk | hk
  · rw [isContainedInKleitmanConfig_of_even hk, isContainedInKleitmanConfig_of_even hk]; constructor
    · rintro ⟨c', hc'⟩; refine ⟨flip c', fun v hv ↦ mem_hammingBall.mpr ?_⟩
      exact (show hammingDist (flip c') v = hammingDist c' (flip v) by
        simp only [hammingDist, flip, ne_eq, xor_ne_iff]).trans_le
        (mem_hammingBall.mp (hc' (mem_image_of_mem flip hv)))
    · rintro ⟨c, hc⟩; refine ⟨flip c, fun w hw ↦ ?_⟩; obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      rw [mem_hammingBall, hdist_flip]; exact mem_hammingBall.mp (hc hv)
  · rw [isContainedInKleitmanConfig_of_odd hk, isContainedInKleitmanConfig_of_odd hk]; constructor
    · rintro ⟨c', i₀, hc'⟩; refine ⟨flip c', i₀, fun v hv ↦ mem_kleitmanOddBall.mpr ?_⟩
      simpa [flip, xor_ne_iff] using mem_kleitmanOddBall.mp (hc' (mem_image_of_mem flip hv))
    · rintro ⟨c, i₀, hc⟩; refine ⟨flip c, i₀, fun w hw ↦ ?_⟩; obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      rw [mem_kleitmanOddBall, hodd_flip]; exact mem_kleitmanOddBall.mp (hc hv)
end ConfigSymmetry
end BallsAndConfigs

/-! ### 2. Kleitman's Isodiametric Theorem (1966) -/

section KleitmanTheorem
section CubeBridge

private def boolSupport {ι : Type*} [Fintype ι] (v : ι → Bool) : Finset ι :=
  univ.filter fun i ↦ v i = true
private lemma boolSupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (boolSupport (ι := ι)) := by
  classical
  intro u v huv; funext i; have hmem : (i ∈ boolSupport u) ↔ (i ∈ boolSupport v) := by rw [huv]
  simp only [boolSupport, mem_filter, mem_univ, true_and] at hmem
  cases hu : u i <;> cases hv : v i <;> simp_all
private lemma hammingDist_eq_card_symmDiff_boolSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → Bool) : hammingDist u v = #(symmDiff (boolSupport u) (boolSupport v)) := by
  rw [hammingDist]; congr 1; ext i
  simp only [boolSupport, mem_filter, mem_univ, true_and, mem_symmDiff]
  cases u i <;> cases v i <;> decide
private lemma erase_symmDiff_boolSupport_eq_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c v : ι → Bool) (i₀ : ι) : (symmDiff (boolSupport c) (boolSupport v)).erase i₀ =
      (univ.erase i₀).filter fun i ↦ c i ≠ v i := by
  ext i; simp only [mem_erase, mem_symmDiff, boolSupport, mem_filter, mem_univ, true_and]
  cases hc : c i <;> cases hv : v i <;> simp [and_comm]
private def boolIndicator {ι : Type*} [DecidableEq ι] (X : Finset ι) : ι → Bool :=
  fun i ↦ decide (i ∈ X)
private lemma boolSupport_boolIndicator {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Finset ι) :
    boolSupport (boolIndicator X) = X := by ext i; simp [boolSupport, boolIndicator]
private lemma hammingDist_boolIndicator {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Finset ι) :
    hammingDist (boolIndicator X) (boolIndicator Y) = #(symmDiff X Y) := by
  rw [hammingDist_eq_card_symmDiff_boolSupport, boolSupport_boolIndicator,
    boolSupport_boolIndicator]
private lemma card_image_boolSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → Bool)) : #(A.image boolSupport) = #A :=
  card_image_of_injective A boolSupport_injective
private lemma card_symmDiff_image_boolSupport_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Finset (ι → Bool)} {k : ℕ} (hA : ∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ k) :
    ∀ X ∈ A.image boolSupport, ∀ Y ∈ A.image boolSupport, #(symmDiff X Y) ≤ k := by
  intro X hX Y hY; obtain ⟨u, hu, rfl⟩ := mem_image.mp hX; obtain ⟨v, hv, rfl⟩ := mem_image.mp hY
  rw [← hammingDist_eq_card_symmDiff_boolSupport]; exact hA u hu v hv
private lemma card_symmDiff_add_two_mul_card_inter {ι : Type*} [DecidableEq ι] (X Y : Finset ι) :
    #(symmDiff X Y) + 2 * #(X ∩ Y) = #X + #Y := by
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff,
    ← card_sdiff_add_card_inter X Y, ← card_sdiff_add_card_inter Y X, inter_comm Y X]; ring
private lemma symmDiff_empty_right {ι : Type*} [DecidableEq ι] (X : Finset ι) :
    symmDiff X ∅ = X := symmDiff_bot X
private lemma empty_symmDiff_left {ι : Type*} [DecidableEq ι] (X : Finset ι) :
    symmDiff ∅ X = X := bot_symmDiff X

end CubeBridge

section CompressionDiam

private lemma symmDiff_compression_le {ι : Type*} [DecidableEq ι] (a : ι)
    {ℱ : Finset (Finset ι)} {k : ℕ} (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ k) :
    ∀ X ∈ 𝓓 a ℱ, ∀ Y ∈ 𝓓 a ℱ, #(symmDiff X Y) ≤ k := by
  intro X hX Y hY
  have hsub (U V : Finset ι) (hVa : a ∉ V) : #(symmDiff U V) ≤ #(symmDiff (insert a U) V) :=
    card_le_card fun x hx ↦ by
      rw [mem_symmDiff] at hx ⊢; rcases hx with ⟨hxU, hxV⟩ | ⟨hxV, hxU⟩
      · exact Or.inl ⟨mem_insert_of_mem hxU, hxV⟩
      · exact Or.inr ⟨hxV, fun h ↦ (mem_insert.mp h).elim (fun ha ↦ hVa (ha ▸ hxV)) hxU⟩
  have hins_eq (U V : Finset ι) (hUa : a ∉ U) (hVa : a ∉ V) :
      symmDiff (insert a U) (insert a V) = symmDiff U V := by
    ext x; simp only [mem_symmDiff, mem_insert]; by_cases hxa : x = a <;> simp [hxa, hUa, hVa]
  have hcross (U V : Finset ι) (hUa : a ∈ U) (hVa : a ∉ V) :
      symmDiff U V = symmDiff (U.erase a) (insert a V) := by
    ext x; simp only [mem_symmDiff, mem_insert, mem_erase]
    by_cases hxa : x = a <;> simp [hxa, hUa, hVa]
  rcases Down.mem_compression.mp hX with ⟨hXℱ, hXe⟩ | ⟨hXn, hXins⟩ <;>
    rcases Down.mem_compression.mp hY with ⟨hYℱ, hYe⟩ | ⟨hYn, hYins⟩
  · exact hℱ X hXℱ Y hYℱ
  · have hYa : a ∉ Y := fun ha ↦ hYn (by rwa [← insert_eq_of_mem ha])
    by_cases hXa : a ∈ X
    · rw [hcross X Y hXa hYa]; exact hℱ (X.erase a) hXe (insert a Y) hYins
    · rw [symmDiff_comm]; exact (hsub Y X hXa).trans (hℱ (insert a Y) hYins X hXℱ)
  · have hXa : a ∉ X := fun ha ↦ hXn (by rwa [← insert_eq_of_mem ha])
    by_cases hYa : a ∈ Y
    · rw [symmDiff_comm, hcross Y X hYa hXa, symmDiff_comm]
      exact hℱ (insert a X) hXins (Y.erase a) hYe
    · exact (hsub X Y hYa).trans (hℱ (insert a X) hXins Y hYℱ)
  · have hXa : a ∉ X := fun ha ↦ hXn (by rwa [← insert_eq_of_mem ha])
    have hYa : a ∉ Y := fun ha ↦ hYn (by rwa [← insert_eq_of_mem ha])
    rw [← hins_eq X Y hXa hYa]; exact hℱ (insert a X) hXins (insert a Y) hYins
private lemma exists_isLowerSet_card_eq_symmDiff_le {ι : Type*} [DecidableEq ι]
    (ℱ : Finset (Finset ι)) {k : ℕ} (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ k) :
    ∃ ℒ : Finset (Finset ι), IsLowerSet (ℒ : Set (Finset ι)) ∧ #ℒ = #ℱ ∧
      ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ k := by
  let w := ∑ X ∈ ℱ, #X; have hw : ∑ X ∈ ℱ, #X = w := rfl; clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    by_cases hlow : IsLowerSet (ℱ : Set (Finset ι)); · exact ⟨ℱ, hlow, rfl, hℱ⟩
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow; push Not at hlow; obtain ⟨a, ha⟩ := hlow
      have hlt : ∑ X ∈ 𝓓 a ℱ, #X < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      obtain ⟨ℒ, hℒlow, hℒcard, hℒdiam⟩ := ih _ hlt (𝓓 a ℱ) (symmDiff_compression_le a hℱ) rfl
      exact ⟨ℒ, hℒlow, hℒcard.trans (Down.card_compression a ℱ), hℒdiam⟩
private lemma card_union_le_of_isLowerSet_symmDiff_le {ι : Type*} [DecidableEq ι]
    {ℒ : Finset (Finset ι)} (hℒ : IsLowerSet (ℒ : Set (Finset ι))) {k : ℕ}
    (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ k) :
    ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(X ∪ Y) ≤ k := fun X hX Y hY ↦ by
  have hsd : symmDiff (X \ Y) Y = X ∪ Y := by
    ext i; simp only [mem_symmDiff, mem_sdiff, mem_union]; tauto
  exact hsd ▸ hdiam (X \ Y) (hℒ sdiff_subset hX) Y hY
private lemma isTIntersecting_compls_of_card_union_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℒ : Finset (Finset ι)} {k : ℕ} (hunion : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(X ∪ Y) ≤ k) :
    ((ℒᶜˢ : Finset (Finset ι)) : Set (Finset ι)).IsTIntersecting (Fintype.card ι - k) := by
  intro A hA B hB; rw [mem_coe, mem_compls] at hA hB; have hle := hunion Aᶜ hA Bᶜ hB
  rw [show A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ by rw [compl_union, compl_compl, compl_compl], card_compl]; omega
private lemma sum_Icc_choose_eq_range {n r : ℕ} (hr : r ≤ n) :
    ∑ i ∈ Icc (n - r) n, n.choose i = ∑ j ∈ range (r + 1), n.choose j :=
  sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j)
    (fun _ hi ↦ by rw [mem_Icc] at hi; rw [mem_range]; omega)
    (fun _ hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega)
    (fun _ hi ↦ by rw [mem_Icc] at hi; omega) (fun _ hj ↦ by rw [mem_range] at hj; omega)
    (fun _ hi ↦ by rw [mem_Icc] at hi; exact (Nat.choose_symm hi.2).symm)
private lemma two_mul_sum_choose_add_choose (m t : ℕ) :
    (∑ j ∈ range (t + 1), (m + 1).choose j) + m.choose t =
      2 * ∑ j ∈ range (t + 1), m.choose j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ (fun j ↦ (m + 1).choose j) (t + 1),
      sum_range_succ (fun j ↦ m.choose j) (t + 1), Nat.choose_succ_succ m t]
    simp only [Nat.succ_eq_add_one] at *; omega
private lemma katonaBound_sub_eq_kleitmanBallBound {d k : ℕ} (hk : k < d) :
    katonaBound d (d - k) = kleitmanBallBound d k := by
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> subst ht
  · rw [← two_mul] at hk ⊢; rw [katonaBound_of_even ⟨d - t, by omega⟩, kleitmanBallBound_two_mul,
      show (d + (d - 2 * t)) / 2 = d - t by omega]; exact sum_Icc_choose_eq_range (by omega)
  · rw [katonaBound_of_odd ⟨d - t - 1, by omega⟩, kleitmanBallBound_two_mul_add_one,
      show (d + (d - (2 * t + 1)) + 1) / 2 = d - t by omega,
      show (d + (d - (2 * t + 1)) - 1) / 2 = d - t - 1 by omega, sum_Icc_choose_eq_range (by omega),
      show (d - 1).choose (d - t - 1) = (d - 1).choose t by
        rw [← Nat.choose_symm (by omega : t ≤ d - 1), show d - 1 - t = d - t - 1 by omega]]
    simpa [show d - 1 + 1 = d by omega] using two_mul_sum_choose_add_choose (d - 1) t

end CompressionDiam

/-- **Kleitman's Isodiametric Theorem (1966)** for finite set families: if `k < Fintype.card ι`
and every pair `X, Y ∈ ℱ` satisfies `#(symmDiff X Y) ≤ k`, then
`#ℱ ≤ Finset.kleitmanBallBound (Fintype.card ι) k`. -/
theorem card_le_kleitmanBallBound_of_card_symmDiff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k < Fintype.card ι) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ k) :
    #ℱ ≤ kleitmanBallBound (Fintype.card ι) k := by
  obtain ⟨ℒ, hℒlow, hℒcard, hℒdiam⟩ := exists_isLowerSet_card_eq_symmDiff_le ℱ hℱ
  have hkat := card_le_katonaBound_of_isTIntersecting (by omega : 1 ≤ Fintype.card ι - k)
    (by omega : Fintype.card ι - k ≤ Fintype.card ι) (isTIntersecting_compls_of_card_union_le
      (card_union_le_of_isLowerSet_symmDiff_le hℒlow hℒdiam))
  rw [card_compls, hℒcard, katonaBound_sub_eq_kleitmanBallBound hk] at hkat; exact hkat

/-- **Kleitman's Isodiametric Theorem (1966)** for binary codes: if `k < Fintype.card ι` and every
pair `u, v ∈ A` satisfies `hammingDist u v ≤ k`, then
`#A ≤ Finset.kleitmanBallBound (Fintype.card ι) k`. -/
theorem card_le_kleitmanBallBound_of_hammingDist_le {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : k < Fintype.card ι) {A : Finset (ι → Bool)}
    (hA : ∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ k) :
    #A ≤ kleitmanBallBound (Fintype.card ι) k := by
  classical
  rw [← card_image_boolSupport A]
  exact card_le_kleitmanBallBound_of_card_symmDiff_le hk (card_symmDiff_image_boolSupport_le hA)

end KleitmanTheorem

/-! ### 3. Frankl's Stability Theorem for Kleitman's Theorem (2017) -/

section FranklStability
section StabilityHelpers

private lemma two_mul_sum_range_add_choose (m t : ℕ) :
    2 * (∑ j ∈ range t, m.choose j) + m.choose t = ∑ j ∈ range (t + 1), (m + 1).choose j := by
  have h := two_mul_sum_choose_add_choose m t
  rw [sum_range_succ (fun j ↦ m.choose j) t, mul_add, two_mul (m.choose t)] at h; omega
private lemma sub_choose_le_of_gt_choose_pred {d t M : ℕ} (ht : 2 ≤ t) (htd : 2 * t + 2 ≤ d)
    (hM : (d - 2).choose (t - 1) < M) :
    t * ((d - t - 1).choose t - 1) ≤ (d - 2 * t - 1) * M := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right] at hM
    have h2 : 2 * (d - 3).choose 2 = (d - 3) * (d - 4) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (d - 3) 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two,
        show d - 3 - 1 = d - 4 by omega] at hdesc; linarith
    have h1 : 1 ≤ (d - 3).choose 2 := Nat.choose_pos (by omega); set x := d - 6
    have hquad : (d - 3) * (d - 4) ≤ (d - 5) * (d - 1) + 2 := by
      rw [show d - 3 = x + 3 by omega, show d - 4 = x + 2 by omega,
        show d - 5 = x + 1 by omega, show d - 1 = x + 5 by omega]; nlinarith
    have hmul : (d - 5) * (d - 1) ≤ (d - 5) * M := Nat.mul_le_mul_left _ (by omega)
    rw [show d - 2 * 2 - 1 = d - 5 by omega, show d - 2 - 1 = d - 3 by omega,
      Nat.mul_sub_left_distrib, mul_one]; omega
  · suffices hbase : t * (d - t - 1).choose t ≤ (d - 2 * t - 1) * (d - 2).choose (t - 1) by
      exact (Nat.mul_le_mul_left t (Nat.sub_le _ _)).trans
        (hbase.trans (Nat.mul_le_mul_left _ hM.le))
    set x := d - (2 * t + 2)
    have hdesc : ∀ m k, m.descFactorial k = ∏ j ∈ range k, (m - j) := fun m k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.descFactorial_succ, prod_range_succ, ih, mul_comm]
    have hLHS : (t - 1).factorial * (t * (d - t - 1).choose t) =
        ((x + 2) * (x + 3)) * ∏ i ∈ range (t - 2), (x + 4 + i) := by
      have hfac : (t - 1).factorial * t = t.factorial := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ t), mul_comm] using
          (Nat.factorial_succ (t - 1)).symm
      rw [← mul_assoc, hfac, ← Nat.descFactorial_eq_factorial_mul_choose, hdesc]
      have hrev : ∏ j ∈ range t, (d - t - 1 - j) = ∏ i ∈ range t, (x + 2 + i) :=
        prod_bij (fun j _ ↦ t - 1 - j) (fun _ hj ↦ by rw [mem_range] at hj ⊢; omega)
          (fun _ hj₁ _ hj₂ _ ↦ by rw [mem_range] at hj₁ hj₂; omega)
          (fun i hi ↦ by
            rw [mem_range] at hi; exact ⟨t - 1 - i, mem_range.mpr (by omega), by omega⟩)
          (fun _ hj ↦ by rw [mem_range] at hj; omega)
      have hid : ∏ i ∈ range (t - 2), (x + 2 + (2 + i)) = ∏ i ∈ range (2 + (t - 2) - 2),
          (x + 4 + i) := by
        rw [show 2 + (t - 2) - 2 = t - 2 by omega]; exact prod_congr rfl fun i _ ↦ by ring
      rw [hrev, show t = 2 + (t - 2) by omega, prod_range_add, prod_range_succ, prod_range_one]
      simp only [add_zero, show x + 2 + 1 = x + 3 by omega, mul_assoc, hid]
    have hRHS : (t - 1).factorial * ((d - 2 * t - 1) * (d - 2).choose (t - 1)) =
        ((x + 1) * (x + 2 * t)) * ∏ i ∈ range (t - 2), (x + t + 2 + i) := by
      rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose, hdesc,
        show t - 1 = 1 + (t - 2) by omega, prod_range_add, prod_range_one, Nat.sub_zero,
        ← mul_assoc, show (d - 2 * t - 1) * (d - 2) = (x + 1) * (x + 2 * t) by
          rw [show d - 2 * t - 1 = x + 1 by omega, show d - 2 = x + 2 * t by omega]]
      congr 1; exact prod_bij (fun i _ ↦ t - 3 - i) (fun _ hi ↦ by rw [mem_range] at hi ⊢; omega)
        (fun _ hi₁ _ hi₂ _ ↦ by rw [mem_range] at hi₁ hi₂; omega)
        (fun j hj ↦ by rw [mem_range] at hj; exact ⟨t - 3 - j, mem_range.mpr (by omega), by omega⟩)
        (fun _ hi ↦ by rw [mem_range] at hi; omega)
    exact Nat.le_of_mul_le_mul_left (hLHS.trans_le ((Nat.mul_le_mul (by nlinarith)
      (prod_le_prod fun _ _ ↦ by omega)).trans_eq hRHS.symm)) (Nat.factorial_pos (t - 1))
private lemma card_compls_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℒ : Finset (Finset ι)) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    #(ℒᶜˢ # (Fintype.card ι - r)) = #(ℒ # r) :=
  card_nbij' compl compl
    (fun _ hA ↦ by rw [mem_coe, mem_slice, mem_compls] at hA; exact mem_coe.mpr (mem_slice.mpr
      ⟨hA.1, by rw [card_compl]; omega⟩))
    (fun _ hA ↦ by rw [mem_coe, mem_slice] at hA; exact mem_coe.mpr (mem_slice.mpr
      ⟨mem_compls.mpr (by simpa using hA.1), by rw [card_compl, hA.2]⟩))
    (fun A _ ↦ compl_compl A) (fun A _ ↦ compl_compl A)
private lemma card_slice_add_card_slice_le_of_isLowerSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℒ : Finset (Finset ι)} (hℒ : IsLowerSet (ℒ : Set (Finset ι))) {k r : ℕ}
    (hkd : k < Fintype.card ι) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ k) :
    #(ℒ # r) + #(ℒ # (k + 1 - r)) ≤ (Fintype.card ι).choose r := by
  set d := Fintype.card ι
  have hkat := card_slice_add_card_slice_le_choose_of_isTIntersecting (α := ι) (t := d - k)
    (k := d - (k + 1 - r)) (by omega) (by omega) (isTIntersecting_compls_of_card_union_le
      (card_union_le_of_isLowerSet_symmDiff_le hℒ hdiam))
  rw [show d + (d - k) - 1 - (d - (k + 1 - r)) = d - r by omega,
    card_compls_slice ℒ (r := k + 1 - r) (by omega), card_compls_slice ℒ (r := r) (by omega),
    Nat.choose_symm (by omega : r ≤ d)] at hkat; omega
private lemma card_eq_sum_slice_Iic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℒ : Finset (Finset ι)} (hℒ : IsLowerSet (ℒ : Set (Finset ι))) {k : ℕ}
    (hkd : k < Fintype.card ι) (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ k) :
    #ℒ = ∑ r ∈ Iic k, #(ℒ # r) := by
  have hunion := card_union_le_of_isLowerSet_symmDiff_le hℒ hdiam; have htotal := sum_card_slice ℒ
  have hpart : Iic k ∪ Ioc k (Fintype.card ι) = Iic (Fintype.card ι) := by
    ext r; simp only [mem_union, mem_Iic, mem_Ioc]; omega
  have hdisj : Disjoint (Iic k) (Ioc k (Fintype.card ι)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_Iic] at h1; rw [mem_Ioc] at h2; omega
  have htop : ∀ r ∈ Ioc k (Fintype.card ι), #(ℒ # r) = 0 := fun r hr ↦ by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro X hX
    have hXX := hunion X (slice_subset hX) X (slice_subset hX)
    rw [union_self, (mem_slice.mp hX).2] at hXX; have := (mem_Ioc.mp hr).1; omega
  rw [← hpart, sum_union hdisj, sum_eq_zero htop, add_zero] at htotal; exact htotal.symm
private lemma sum_slice_pair_le_of_isLowerSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℒ : Finset (Finset ι)} (hℒ : IsLowerSet (ℒ : Set (Finset ι))) {k m : ℕ}
    (hkd : k < Fintype.card ι) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ k + 1)
    (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ k) :
    (∑ r ∈ Ico 1 m, #(ℒ # r)) + (∑ j ∈ Ico (k + 2 - m) (k + 1), #(ℒ # j)) ≤
      ∑ r ∈ Ico 1 m, (Fintype.card ι).choose r := by
  have hbij : ∑ j ∈ Ico (k + 2 - m) (k + 1), #(ℒ # j) = ∑ r ∈ Ico 1 m, #(ℒ # (k + 1 - r)) :=
    sum_nbij' (fun j ↦ k + 1 - j) (fun r ↦ k + 1 - r)
      (fun _ hj ↦ by rw [mem_Ico] at hj ⊢; omega) (fun _ hr ↦ by rw [mem_Ico] at hr ⊢; omega)
      (fun _ hj ↦ by rw [mem_Ico] at hj; omega) (fun _ hr ↦ by rw [mem_Ico] at hr; omega)
      (fun _ hj ↦ by rw [mem_Ico] at hj; congr 2; omega)
  rw [hbij, ← sum_add_distrib]
  exact sum_le_sum fun r hr ↦ card_slice_add_card_slice_le_of_isLowerSet hℒ hkd
    (mem_Ico.mp hr).1 (by have := (mem_Ico.mp hr).2; omega) hdiam
private lemma card_middle_pair_le_of_isLowerSet_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℒ : Finset (Finset ι)} (hℒ : IsLowerSet (ℒ : Set (Finset ι))) {t : ℕ} (ht1 : 1 ≤ t)
    (htd : 2 * t + 2 ≤ Fintype.card ι) (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ 2 * t)
    (hℬne : (ℒ # (t + 1)).Nonempty) :
    #(ℒ # t) + #(ℒ # (t + 1)) ≤
      (Fintype.card ι).choose t - (Fintype.card ι - t - 1).choose t + 1 := by
  set d := Fintype.card ι; set 𝒜 := ℒ # t; set ℬ := ℒ # (t + 1)
  have hunion := card_union_le_of_isLowerSet_symmDiff_le hℒ hdiam
  have h𝒜_sz : (𝒜 : Set (Finset ι)).Sized t := sized_slice
  have hℬ_sz : (ℬ : Set (Finset ι)).Sized (t + 1) := sized_slice
  have hcross : Set.CrossIntersecting (𝒜 : Set (Finset ι)) (ℬ : Set (Finset ι)) := by
    intro A hA B hB hdisj; have hAB := hunion A (slice_subset hA) B (slice_subset hB)
    rw [card_union_of_disjoint hdisj, h𝒜_sz hA, hℬ_sz hB] at hAB; omega
  by_cases hℬ_hi : #ℬ ≤ (d - 2).choose (t - 1)
  · dsimp only [d] at hℬ_hi
    have hkz := card_add_card_le_choose_sub_add_of_crossIntersecting_univ (α := ι) (a := t)
      (b := t + 1) (j := t + 1) ht1 (by omega) (by omega) (by omega) le_rfl h𝒜_sz hℬ_sz hcross
      (by rw [Nat.sub_self, Nat.choose_zero_right]; exact hℬne.card_pos)
      (fun _ ↦ by simpa [show Fintype.card ι - (t + 1 + 1 - t) = Fintype.card ι - 2 by omega]
        using hℬ_hi)
    have h1 : (Fintype.card ι - (t + 1)).choose 0 = 1 := by simp
    simpa [h1, show Fintype.card ι - (t + 1) = Fintype.card ι - t - 1 by omega] using hkz.1
  · push Not at hℬ_hi
    have hℬ_2int : (ℬ : Set (Finset ι)).IsTIntersecting 2 := by
      intro B₁ hB₁ B₂ hB₂; by_contra! hlt
      have hsdiff : t ≤ #(B₂ \ B₁) := by
        have hsub := card_sdiff_add_card_inter B₂ B₁; rw [hℬ_sz hB₂, inter_comm] at hsub; omega
      obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hsdiff
      have hAB₁ := hunion A (hℒ (hAsub.trans sdiff_subset) (slice_subset hB₂)) B₁ (slice_subset hB₁)
      have hdisj : Disjoint A B₁ :=
        disjoint_left.mpr fun x hxA hxB₁ ↦ (mem_sdiff.mp (hAsub hxA)).2 hxB₁
      rw [card_union_of_disjoint hdisj, hAcard, hℬ_sz hB₁] at hAB₁; omega
    have ht2 : 2 ≤ t := by
      by_contra! ht1'; obtain rfl : t = 1 := by omega
      have hle1 : #ℬ ≤ 1 := card_le_one.mpr fun B₁ hB₁ B₂ hB₂ ↦ by
        have h12 := hℬ_2int hB₁ hB₂; have hc1 := hℬ_sz hB₁; have hc2 := hℬ_sz hB₂
        exact (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by omega))
      simp only [Nat.sub_self, Nat.choose_zero_right] at hℬ_hi; omega
    have hℬcs_sz : (ℬᶜˢ : Set (Finset ι)).Sized (d - t - 1) := by
      have h := hℬ_sz.compls; rwa [show d - (t + 1) = d - t - 1 by omega] at h
    have hℬcs_t : (ℬᶜˢ : Set (Finset ι)).IsTIntersecting (d - 2 * t) := by
      intro C₁ hC₁ C₂ hC₂; rw [mem_coe, mem_compls] at hC₁ hC₂
      have h12 := hℬ_2int hC₁ hC₂; have hc1 := hℬ_sz hC₁; have hc2 := hℬ_sz hC₂
      have hcu := card_union_add_card_inter C₁ᶜ C₂ᶜ; have hle := (C₁ᶜ ∪ C₂ᶜ).card_le_univ
      rw [show C₁ ∩ C₂ = (C₁ᶜ ∪ C₂ᶜ)ᶜ by rw [compl_union, compl_compl, compl_compl], card_compl]
      omega
    have hkat := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting
      (t := d - 2 * t) (k := d - t - 1) (by omega) (by omega) hℬcs_sz hℬcs_t
    rw [card_compls, show d - t - 1 - (d - 2 * t) + 1 = t by omega,
      show d - 2 * t - 1 = d - (t + 1) - t by omega] at hkat
    have hsh := card_add_card_shadow_iterate_compls_le_choose (α := ι) (a := t + 1) (b := t)
      (by omega) hℬ_sz h𝒜_sz hcross.symm
    have hmul : t * (#𝒜 + #ℬ) + t * ((d - t - 1).choose t - 1) ≤ t * d.choose t :=
      calc t * (#𝒜 + #ℬ) + t * ((d - t - 1).choose t - 1)
          ≤ t * (#𝒜 + #ℬ) + (d - 2 * t - 1) * #ℬ :=
            Nat.add_le_add_left (sub_choose_le_of_gt_choose_pred ht2 htd hℬ_hi) _
        _ = t * #𝒜 + (d - t - 1) * #ℬ := by rw [show d - t - 1 = t + (d - 2 * t - 1) by omega]; ring
        _ ≤ t * #𝒜 + t * #(∂^[d - (t + 1) - t] ℬᶜˢ) := Nat.add_le_add_left hkat _
        _ = t * (#𝒜 + #(∂^[d - (t + 1) - t] ℬᶜˢ)) := by rw [Nat.mul_add]
        _ ≤ t * d.choose t := Nat.mul_le_mul_left t hsh
    rw [← Nat.mul_add] at hmul; have hcancel := Nat.le_of_mul_le_mul_left hmul ht1
    have h1le : 1 ≤ (d - t - 1).choose t := Nat.choose_pos (by omega); dsimp only [d] at *; omega
private lemma card_le_kleitmanStability_even_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht1 : 1 ≤ t) (htd : 2 * t + 2 ≤ Fintype.card ι) {ℒ : Finset (Finset ι)}
    (hℒ : IsLowerSet (ℒ : Set (Finset ι))) (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ 2 * t)
    (hnot : ¬ ∃ C : Finset ι, ∀ X ∈ ℒ, #(symmDiff X C) ≤ t) :
    #ℒ ≤ (∑ i ∈ range (t + 1), (Fintype.card ι).choose i) -
      (Fintype.card ι - t - 1).choose t + 1 := by
  set d := Fintype.card ι
  have hℬne : (ℒ # (t + 1)).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hemp
    apply hnot; refine ⟨∅, fun X hX ↦ ?_⟩; rw [symmDiff_empty_right]; by_contra! hgt
    obtain ⟨Y, hYX, hYcard⟩ := exists_subset_card_eq hgt; exact hemp Y (mem_slice.mpr ⟨hℒ hYX hX,
      hYcard⟩)
  have hmid := card_middle_pair_le_of_isLowerSet_even hℒ ht1 htd hdiam hℬne
  have h0 : #(ℒ # 0) ≤ d.choose 0 := by simpa [d] using (sized_slice (𝒜 := ℒ) (r := 0)).card_le
  have hsum_all := card_eq_sum_slice_Iic hℒ (by omega : 2 * t < d) hdiam
  have hpair_sum := sum_slice_pair_le_of_isLowerSet hℒ (k := 2 * t) (m := t)
    (by omega) ht1 (by omega) hdiam; rw [show 2 * t + 2 - t = t + 2 by omega] at hpair_sum
  have hsplit_ℒ : ∑ r ∈ Iic (2 * t), #(ℒ # r) =
      #(ℒ # 0) + (∑ r ∈ Ico 1 t, #(ℒ # r)) + (#(ℒ # t) + #(ℒ # (t + 1))) +
        (∑ j ∈ Ico (t + 2) (2 * t + 1), #(ℒ # j)) := by
    rw [show Iic (2 * t) = Ico 0 (2 * t + 1) by ext r; simp only [mem_Iic, mem_Ico]; omega,
      sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * t + 1),
      ← sum_Ico_consecutive _ ht1 (by omega : t ≤ 2 * t + 1),
      sum_eq_sum_Ico_succ_bot (by omega : t < 2 * t + 1),
      sum_eq_sum_Ico_succ_bot (by omega : t + 1 < 2 * t + 1)]; ring
  have hsplit_choose : ∑ i ∈ range (t + 1), d.choose i =
      d.choose 0 + (∑ r ∈ Ico 1 t, d.choose r) + d.choose t := by
    rw [sum_range_succ, sum_range_eq_add_Ico _ ht1, Nat.choose_zero_right]
  have hle_choose : (d - t - 1).choose t ≤ d.choose t := Nat.choose_le_choose t (by omega)
  dsimp only [d] at *; omega
private lemma card_le_kleitmanStability_odd_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht1 : 1 ≤ t) (htd : 2 * t + 3 ≤ Fintype.card ι) {ℒ : Finset (Finset ι)}
    (hℒ : IsLowerSet (ℒ : Set (Finset ι)))
    (hdiam : ∀ X ∈ ℒ, ∀ Y ∈ ℒ, #(symmDiff X Y) ≤ 2 * t + 1)
    (hnot : ¬ ∃ (C : Finset ι) (i₀ : ι), ∀ X ∈ ℒ, #((symmDiff X C).erase i₀) ≤ t) :
    #ℒ ≤ 2 * (∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i) -
      (Fintype.card ι - t - 2).choose t + 1 := by
  set d := Fintype.card ι; have hunion := card_union_le_of_isLowerSet_symmDiff_le hℒ hdiam
  set ℳ := ℒ # (t + 1); have hℳ_sz : (ℳ : Set (Finset ι)).Sized (t + 1) := sized_slice
  have hℳ_int : (ℳ : Set (Finset ι)).Intersecting := fun A hA B hB hdisj ↦ by
    have hAB := hunion A (slice_subset hA) B (slice_subset hB)
    rw [card_union_of_disjoint hdisj, hℳ_sz hA, hℳ_sz hB] at hAB; omega
  have hℳ_not_star : ¬ Set.IsStarFamily (ℳ : Set (Finset ι)) := by
    rintro ⟨i₀, hi₀⟩; apply hnot; refine ⟨∅, i₀, fun X hX ↦ ?_⟩; rw [symmDiff_empty_right]
    by_contra! hgt; obtain ⟨Y, hYsub, hYcard⟩ := exists_subset_card_eq hgt
    exact notMem_erase i₀ X
      (hYsub (hi₀ (mem_slice.mpr ⟨hℒ (hYsub.trans (erase_subset _ _)) hX, hYcard⟩)))
  have hhm := card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily (α := ι) (k := t + 1)
    (by omega) (by omega) hℳ_sz hℳ_int hℳ_not_star
  rw [Nat.add_sub_cancel, show d - (t + 1) - 1 = d - t - 2 by omega] at hhm
  have h0 : #(ℒ # 0) ≤ d.choose 0 := by simpa [d] using (sized_slice (𝒜 := ℒ) (r := 0)).card_le
  have hsum_all := card_eq_sum_slice_Iic hℒ (by omega : 2 * t + 1 < d) hdiam
  have hpair_sum := sum_slice_pair_le_of_isLowerSet hℒ (k := 2 * t + 1) (m := t + 1)
    (by omega) (by omega) (by omega) hdiam
  rw [show 2 * t + 1 + 2 - (t + 1) = t + 2 by omega, show 2 * t + 1 + 1 = 2 * t + 2 by omega]
    at hpair_sum
  have hsplit_ℒ : ∑ r ∈ Iic (2 * t + 1), #(ℒ # r) =
      #(ℒ # 0) + (∑ r ∈ Ico 1 (t + 1), #(ℒ # r)) + #ℳ +
        (∑ j ∈ Ico (t + 2) (2 * t + 2), #(ℒ # j)) := by
    rw [show Iic (2 * t + 1) = Ico 0 (2 * t + 2) by ext r; simp only [mem_Iic, mem_Ico]; omega,
      sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * t + 2),
      ← sum_Ico_consecutive _ (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ 2 * t + 2),
      sum_eq_sum_Ico_succ_bot (by omega : t + 1 < 2 * t + 2)]; ring
  have hsplit_choose : ∑ i ∈ range (t + 1), d.choose i =
      d.choose 0 + ∑ r ∈ Ico 1 (t + 1), d.choose r := by
    rw [sum_range_eq_add_Ico _ (by omega : 0 < t + 1), Nat.choose_zero_right]
  have hpas : (∑ i ∈ range (t + 1), d.choose i) + (d - 1).choose t =
      2 * ∑ i ∈ range (t + 1), (d - 1).choose i := by
    simpa [show d - 1 + 1 = d by omega] using two_mul_sum_choose_add_choose (d - 1) t
  have hle_choose : (d - t - 2).choose t ≤ (d - 1).choose t := Nat.choose_le_choose t (by omega)
  dsimp only [d] at *; omega
private noncomputable def projSub {ι : Type*} (p : ι → Prop) (S : Finset ι) :
    Finset {x : ι // p x} := S.preimage Subtype.val Subtype.val_injective.injOn
private lemma mem_projSub {ι : Type*} {p : ι → Prop} {S : Finset ι}
    {x : {x : ι // p x}} : x ∈ projSub p S ↔ x.val ∈ S := mem_preimage
private lemma card_projSub {ι : Type*} {p : ι → Prop}
    {S : Finset ι} (hS : ∀ x ∈ S, p x) : #(projSub p S) = #S := by
  classical
  let emb : {x : ι // p x} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (projSub p S).map emb = S := by
    ext x; simp only [mem_map, mem_projSub, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hS x hx⟩, hx, rfl⟩⟩
  rw [← card_map emb, hmap]
private lemma eq_of_projSub_eq {ι : Type*} {p : ι → Prop}
    {X Y : Finset ι} (hX : ∀ x ∈ X, p x) (hY : ∀ x ∈ Y, p x)
    (h : projSub p X = projSub p Y) : X = Y := by
  ext x; exact
    ⟨fun hx ↦ mem_projSub.mp (h ▸ (mem_projSub.mpr hx : (⟨x, hX x hx⟩ : {y // p y}) ∈ projSub p X)),
     fun hx ↦ mem_projSub.mp (h.symm ▸ (mem_projSub.mpr hx :
       (⟨x, hY x hx⟩ : {y // p y}) ∈ projSub p Y))⟩
private lemma disjoint_projSub_iff {ι : Type*} {p : ι → Prop}
    {X Y : Finset ι} (hX : ∀ x ∈ X, p x) :
    Disjoint (projSub p X) (projSub p Y) ↔ Disjoint X Y := by
  rw [disjoint_left, disjoint_left]
  exact ⟨fun h _ hxX hxY ↦ @h ⟨_, hX _ hxX⟩ (mem_projSub.mpr hxX) (mem_projSub.mpr hxY),
    fun h x hxX hxY ↦ h (mem_projSub.mp hxX) (mem_projSub.mp hxY)⟩
private lemma symmDiff_cancel_right_both {ι : Type*} [DecidableEq ι] (X Y C : Finset ι) :
    symmDiff (symmDiff X C) (symmDiff Y C) = symmDiff X Y := by ext x; simp [mem_symmDiff]; tauto
private lemma symmDiff_assoc_comm {ι : Type*} [DecidableEq ι] (X C D : Finset ι) :
    symmDiff (symmDiff X C) D = symmDiff X (symmDiff D C) := by ext x; simp [mem_symmDiff]; tauto
private lemma symmDiff_image_compression_comm {ι : Type*} [DecidableEq ι]
    (a : ι) (C : Finset ι) (haC : a ∉ C) (ℱ : Finset (Finset ι)) :
    𝓓 a (ℱ.image fun X ↦ symmDiff X C) = (𝓓 a ℱ).image fun X ↦ symmDiff X C := by
  have hinvol (X : Finset ι) : symmDiff (symmDiff X C) C = X := symmDiff_symmDiff_cancel_right C X
  have hmem_im (X : Finset ι) (𝒢 : Finset (Finset ι)) :
      (X ∈ 𝒢.image fun Z ↦ symmDiff Z C) ↔ symmDiff X C ∈ 𝒢 :=
    ⟨fun h ↦ by obtain ⟨Z, hZ, rfl⟩ := mem_image.mp h; rwa [hinvol Z],
      fun h ↦ mem_image.mpr ⟨symmDiff X C, h, hinvol X⟩⟩
  have her (X : Finset ι) : symmDiff (X.erase a) C = (symmDiff X C).erase a := by
    ext x; simp only [mem_symmDiff, mem_erase]; by_cases hxa : x = a <;> simp [hxa, haC]
  have hins (X : Finset ι) : symmDiff (insert a X) C = insert a (symmDiff X C) := by
    ext x; simp only [mem_symmDiff, mem_insert]; by_cases hxa : x = a <;> simp [hxa, haC]
  ext X; rw [Down.mem_compression, hmem_im, hmem_im, hmem_im, her, hins, hmem_im,
    Down.mem_compression]
private lemma erase_mem_compression_of_notMem {ι : Type*} [DecidableEq ι] {a : ι}
    {ℱ : Finset (Finset ι)} {X : Finset ι} (hX : X ∈ ℱ) (hXnot : X ∉ 𝓓 a ℱ) :
    a ∈ X ∧ X.erase a ∈ 𝓓 a ℱ := by
  have her_not : X.erase a ∉ ℱ := fun h ↦ hXnot (Down.mem_compression.mpr (Or.inl ⟨hX, h⟩))
  have haX : a ∈ X := by by_contra ha; rw [erase_eq_of_notMem ha] at her_not; exact her_not hX
  exact ⟨haX, Down.mem_compression.mpr (Or.inr ⟨her_not, by rwa [insert_erase haX]⟩)⟩
private lemma card_image_symmDiff_const {ι : Type*} [DecidableEq ι] (ℱ : Finset (Finset ι))
    (C : Finset ι) : #(ℱ.image fun X ↦ symmDiff X C) = #ℱ :=
  card_image_of_injOn fun X _ Y _ h ↦ by
    have := congrArg (fun Z ↦ symmDiff Z C) h; simpa [symmDiff_symmDiff_cancel_right C] using this
private lemma card_symmDiff_image_symmDiff_const {ι : Type*} [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {C : Finset ι} {k : ℕ}
    (hdiam : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ k) :
    ∀ X ∈ ℱ.image fun Z ↦ symmDiff Z C, ∀ Y ∈ ℱ.image fun Z ↦ symmDiff Z C,
      #(symmDiff X Y) ≤ k := fun X hX Y hY ↦ by
  obtain ⟨X₀, hX₀, rfl⟩ := mem_image.mp hX; obtain ⟨Y₀, hY₀, rfl⟩ := mem_image.mp hY
  rw [symmDiff_cancel_right_both]; exact hdiam X₀ hX₀ Y₀ hY₀
private lemma card_le_kleitmanStability_even_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht1 : 1 ≤ t) (htd : 2 * t + 2 ≤ Fintype.card ι) :
    ∀ (w : ℕ) (ℱ : Finset (Finset ι)), ∑ X ∈ ℱ, #X = w →
      (∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 2 * t) →
      (¬ ∃ C : Finset ι, ∀ X ∈ ℱ, #(symmDiff X C) ≤ t) →
      #ℱ ≤ (∑ i ∈ range (t + 1), (Fintype.card ι).choose i) -
        (Fintype.card ι - t - 1).choose t + 1 := by
  set d := Fintype.card ι; intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro ℱ hw hdiam hnot; by_cases hlow : IsLowerSet (ℱ : Set (Finset ι))
    · exact card_le_kleitmanStability_even_lower ht1 htd hlow hdiam hnot
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow; push Not at hlow; obtain ⟨a, ha⟩ := hlow
      have hlt : ∑ X ∈ 𝓓 a ℱ, #X < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      have hcomp_diam := symmDiff_compression_le a hdiam
      by_cases hcomp_not : ¬ ∃ C : Finset ι, ∀ X ∈ 𝓓 a ℱ, #(symmDiff X C) ≤ t
      · rw [← Down.card_compression a ℱ]; exact ih _ hlt (𝓓 a ℱ) rfl hcomp_diam hcomp_not
      · push Not at hcomp_not; obtain ⟨C, hC⟩ := hcomp_not
        have haC : a ∉ C := fun haC ↦ hnot ⟨C, fun X hX ↦ by
          by_cases hXsh : X ∈ 𝓓 a ℱ; · exact hC X hXsh
          · obtain ⟨haX, her_mem⟩ := erase_mem_compression_of_notMem hX hXsh
            refine (card_le_card (fun x hx ↦ ?_)).trans (hC (X.erase a) her_mem)
            rw [mem_symmDiff] at hx ⊢; by_cases hxa : x = a
            · subst hxa; exact (hx.elim (fun h ↦ h.2 haC) fun h ↦ h.2 haX).elim
            · simpa [mem_erase, hxa] using hx⟩
        let ℱ' : Finset (Finset ι) := ℱ.image fun X ↦ symmDiff X C
        have hℱ'_card : #ℱ' = #ℱ := card_image_symmDiff_const ℱ C
        have hℱ'_diam := card_symmDiff_image_symmDiff_const (C := C) hdiam
        have hℱ'_not : ¬ ∃ D : Finset ι, ∀ X ∈ ℱ', #(symmDiff X D) ≤ t := by
          rintro ⟨D, hD⟩; apply hnot; refine ⟨symmDiff D C, fun X hX ↦ ?_⟩
          have h := hD (symmDiff X C) (mem_image_of_mem _ hX); rwa [symmDiff_assoc_comm] at h
        have hℱ'_comp : ∀ Y ∈ 𝓓 a ℱ', #Y ≤ t := by
          rw [symmDiff_image_compression_comm a C haC ℱ]
          intro Y hY; obtain ⟨X, hX, rfl⟩ := mem_image.mp hY; exact hC X hX
        have hℱ'_er : ∀ X ∈ ℱ', #(X.erase a) ≤ t := fun X hX ↦ by
          by_cases hXsh : X ∈ 𝓓 a ℱ'
          · exact (card_le_card (erase_subset a X)).trans (hℱ'_comp X hXsh)
          · exact hℱ'_comp (X.erase a) (erase_mem_compression_of_notMem hX hXsh).2
        let ℱ_lt := {X ∈ ℱ' | #(X.erase a) < t}; let ℱ_ge := {X ∈ ℱ' | ¬ #(X.erase a) < t}
        let ℱ_a1 := {X ∈ ℱ_ge | a ∈ X}; let ℱ_a0 := {X ∈ ℱ_ge | a ∉ X}
        have hsplit : #ℱ' = #ℱ_lt + #ℱ_a0 + #ℱ_a1 := by
          have h1 := card_filter_add_card_filter_not (s := ℱ') (fun X ↦ #(X.erase a) < t)
          have h2 := card_filter_add_card_filter_not (s := ℱ_ge) (fun X ↦ a ∈ X)
          change #ℱ_lt + #ℱ_ge = #ℱ' at h1; change #ℱ_a1 + #ℱ_a0 = #ℱ_ge at h2; omega
        let ι' := {x : ι // x ≠ a}
        have hcard_ι' : Fintype.card ι' = d - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hℱ_lt_le : #ℱ_lt ≤ 2 * ∑ i ∈ range t, (d - 1).choose i := by
          let smallSub : Finset (Finset ι') := {S : Finset ι' | #S < t}
          have hinj : #ℱ_lt ≤ #((univ : Finset Bool) ×ˢ smallSub) := by
            refine card_le_card_of_injOn (fun X ↦ (decide (a ∈ X), projSub (· ≠ a) (X.erase a)))
              (fun _ hX ↦ mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
                by rw [card_projSub (p := (· ≠ a)) fun _ hx ↦ ne_of_mem_erase hx]
                   exact (mem_filter.mp (mem_coe.mp hX)).2⟩⟩)) (fun X _ Y _ hXY ↦ ?_)
            have her := eq_of_projSub_eq (p := (· ≠ a)) (fun _ hx ↦ ne_of_mem_erase hx)
              (fun _ hy ↦ ne_of_mem_erase hy) (congrArg Prod.snd hXY)
            have hb := congrArg Prod.fst hXY; by_cases haX : a ∈ X
            · rw [← insert_erase haX, ← insert_erase (by simpa [haX] using hb : a ∈ Y), her]
            · have haY : a ∉ Y := by simpa [haX] using hb
              rwa [← erase_eq_of_notMem haX, ← erase_eq_of_notMem haY]
          calc #ℱ_lt ≤ #((univ : Finset Bool) ×ˢ smallSub) := hinj
            _ = 2 * ∑ i ∈ range t, (d - 1).choose i := by
              rw [card_product, card_univ, Fintype.card_bool, card_filter_lt_finset, hcard_ι']
        have h0_mem {X : Finset ι} (hX : X ∈ ℱ_a0) : X ∈ ℱ' ∧ a ∉ X ∧ #X = t := by
          obtain ⟨hge, haX⟩ := mem_filter.mp hX; obtain ⟨hXℱ, hge'⟩ := mem_filter.mp hge
          have := hℱ'_er X hXℱ; rw [erase_eq_of_notMem haX] at hge' this; exact ⟨hXℱ, haX, by omega⟩
        have h1_mem {X : Finset ι} (hX : X ∈ ℱ_a1) : X ∈ ℱ' ∧ a ∈ X ∧ #(X.erase a) = t := by
          obtain ⟨hge, haX⟩ := mem_filter.mp hX; obtain ⟨hXℱ, _⟩ := mem_filter.mp hge
          have := hℱ'_er X hXℱ; exact ⟨hXℱ, haX, by omega⟩
        let 𝒜 : Finset (Finset ι') := ℱ_a0.image fun X ↦ projSub (· ≠ a) X
        let ℬ : Finset (Finset ι') := ℱ_a1.image fun X ↦ projSub (· ≠ a) (X.erase a)
        have h𝒜_card : #𝒜 = #ℱ_a0 := card_image_of_injOn fun X hX Y hY hXY ↦
          eq_of_projSub_eq (p := (· ≠ a)) (fun _ hx h ↦ (h0_mem (mem_coe.mp hX)).2.1 (h ▸ hx))
            (fun _ hy h ↦ (h0_mem (mem_coe.mp hY)).2.1 (h ▸ hy)) hXY
        have hℬ_card : #ℬ = #ℱ_a1 := card_image_of_injOn fun X hX Y hY hXY ↦ by
          have her := eq_of_projSub_eq (p := (· ≠ a)) (fun _ hx ↦ ne_of_mem_erase hx)
            (fun _ hy ↦ ne_of_mem_erase hy) hXY
          rw [← insert_erase (h1_mem (mem_coe.mp hX)).2.1,
            ← insert_erase (h1_mem (mem_coe.mp hY)).2.1, her]
        have h𝒜_sz : (𝒜 : Set (Finset ι')).Sized t := fun _ hA ↦ by
          obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hA); obtain ⟨_, haX, hc⟩ := h0_mem hX
          rw [card_projSub (p := (· ≠ a)) fun _ hx heq ↦ haX (heq ▸ hx), hc]
        have hℬ_sz : (ℬ : Set (Finset ι')).Sized t := fun _ hB ↦ by
          obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hB)
          rw [card_projSub (p := (· ≠ a)) fun _ hx ↦ ne_of_mem_erase hx, (h1_mem hX).2.2]
        have hcross : Set.CrossIntersecting (𝒜 : Set (Finset ι')) (ℬ : Set (Finset ι')) := by
          intro _ hA _ hB hdisj
          obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hA)
          obtain ⟨Y, hY, rfl⟩ := mem_image.mp (mem_coe.mp hB)
          obtain ⟨hXℱ, haX, hXc⟩ := h0_mem hX; obtain ⟨hYℱ, haY, hYc⟩ := h1_mem hY
          have hdisjXY : Disjoint X (Y.erase a) :=
            (disjoint_projSub_iff (p := (· ≠ a)) (fun _ hx heq ↦ haX (heq ▸ hx))).mp hdisj
          have hsub : insert a (X ∪ Y.erase a) ⊆ symmDiff X Y := fun x hx ↦ by
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_symmDiff.mpr (Or.inr ⟨haY, haX⟩)
            · rcases mem_union.mp hx' with hxX | hxY
              · exact mem_symmDiff.mpr (Or.inl ⟨hxX, fun hxY ↦
                  disjoint_left.mp hdisjXY hxX (mem_erase.mpr ⟨fun h ↦ haX (h ▸ hxX), hxY⟩)⟩)
              · exact mem_symmDiff.mpr (Or.inr ⟨mem_of_mem_erase hxY,
                  fun hxX ↦ disjoint_left.mp hdisjXY hxX hxY⟩)
          have hge := card_le_card hsub
          rw [card_insert_of_notMem (fun h ↦ (mem_union.mp h).elim haX (notMem_erase a Y)),
            card_union_of_disjoint hdisjXY, hXc, hYc] at hge
          have hle := hℱ'_diam X hXℱ Y hYℱ; omega
        have h𝒜_ne : 𝒜.Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty, ← card_eq_zero, h𝒜_card, card_eq_zero,
            eq_empty_iff_forall_notMem] at hemp
          apply hℱ'_not; refine ⟨{a}, fun X hX ↦ ?_⟩; by_cases haX : a ∈ X
          · have heq : symmDiff X {a} = X.erase a := by
              ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]
              by_cases hxa : x = a <;> simp [hxa, haX]
            exact heq ▸ hℱ'_er X hX
          · have hlt_t : #X < t := by
              have := hℱ'_er X hX; rw [erase_eq_of_notMem haX] at this
              by_contra! hge; exact hemp X (mem_filter.mpr ⟨mem_filter.mpr
                ⟨hX, by rw [erase_eq_of_notMem haX]; omega⟩, haX⟩)
            have heq : symmDiff X {a} = insert a X := by
              ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
              by_cases hxa : x = a <;> simp [hxa, haX]
            rw [heq, card_insert_of_notMem haX]; omega
        have hℬ_ne : ℬ.Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty, ← card_eq_zero, hℬ_card, card_eq_zero,
            eq_empty_iff_forall_notMem] at hemp
          apply hℱ'_not; refine ⟨∅, fun X hX ↦ ?_⟩; rw [symmDiff_empty_right]; by_cases haX : a ∈ X
          · have hlt_t : #(X.erase a) < t := by
              by_contra! hge; exact hemp X (mem_filter.mpr ⟨mem_filter.mpr ⟨hX, by omega⟩, haX⟩)
            have := card_erase_add_one haX; omega
          · simpa [erase_eq_of_notMem haX] using hℱ'_er X hX
        have hhm := card_add_card_le_of_sized_crossIntersecting (α := ι') (r := t) ht1
          (by rw [hcard_ι']; omega) h𝒜_ne hℬ_ne h𝒜_sz hℬ_sz hcross
        rw [h𝒜_card, hℬ_card, hcard_ι', show d - 1 - t = d - t - 1 by omega] at hhm
        have hpas := two_mul_sum_range_add_choose (d - 1) t
        rw [show d - 1 + 1 = d by omega] at hpas
        have hle_c : (d - t - 1).choose t ≤ (d - 1).choose t := Nat.choose_le_choose t (by omega)
        dsimp only [d] at *; omega
private lemma ne_of_card_symmDiff_le_one {ι : Type*} [DecidableEq ι] {ℱ : Finset (Finset ι)}
    (hdiam : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 1) (hcard : 1 < #ℱ) :
    ∃ (C : Finset ι) (i₀ : ι), ∀ X ∈ ℱ, #((symmDiff X C).erase i₀) ≤ 0 := by
  obtain ⟨X₀, hX₀, X₁, hX₁, hne⟩ := one_lt_card.mp hcard
  have hsd1 : #(symmDiff X₀ X₁) = 1 := by
    have hle := hdiam X₀ hX₀ X₁ hX₁
    have hpos : 0 < #(symmDiff X₀ X₁) :=
      card_pos.mpr (ne_empty_iff_nonempty.mp fun h ↦ hne (symmDiff_eq_empty.mp h))
    omega
  obtain ⟨i₀, hi₀⟩ := card_eq_one.mp hsd1
  refine ⟨X₀, i₀, fun Z hZ ↦ ?_⟩; rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro j hj; rw [mem_erase] at hj
  have hZ0 := hdiam Z hZ X₀ hX₀; have hZ1 := hdiam Z hZ X₁ hX₁
  have htri : symmDiff Z X₁ = symmDiff (symmDiff Z X₀) (symmDiff X₀ X₁) := by
    ext x; simp only [mem_symmDiff]; tauto
  have hj1 : j ∈ symmDiff Z X₁ := by
    rw [htri, hi₀, mem_symmDiff, mem_singleton]; exact Or.inl ⟨hj.2, hj.1⟩
  by_cases hi₀Z : i₀ ∈ symmDiff Z X₀
  · have h2 := card_le_card (insert_subset hj.2 (singleton_subset_iff.mpr hi₀Z))
    rw [card_pair hj.1] at h2; omega
  · have hi₀Z1 : i₀ ∈ symmDiff Z X₁ := by
      rw [htri, hi₀, mem_symmDiff, mem_singleton]; exact Or.inr ⟨rfl, hi₀Z⟩
    have h2 := card_le_card (insert_subset hj1 (singleton_subset_iff.mpr hi₀Z1))
    rw [card_pair hj.1] at h2; omega
private lemma bool_eq_not_of_ne (x b : Bool) (h : x ≠ b) : x = !b := by
  cases x <;> cases b <;> first | rfl | exact absurd rfl h
private lemma exists_oddBall_of_erase_le_of_flag {ι : Type*} [DecidableEq ι]
    {ℱ' : Finset (Finset ι)} {x y : ι} {t : ℕ}
    (her : ∀ X ∈ ℱ', #((X.erase x).erase y) ≤ t) (b : Bool)
    (hflag : ∀ X ∈ ℱ', #((X.erase x).erase y) = t → decide (x ∈ X) = b) :
    ∃ C : Finset ι, ∀ X ∈ ℱ', #((symmDiff X C).erase y) ≤ t := by
  refine ⟨if b then {x} else ∅, fun X hX ↦ ?_⟩
  by_cases hlt_t : #((X.erase x).erase y) < t
  · have hsub : (symmDiff X (if b then {x} else ∅)).erase y ⊆ insert x ((X.erase x).erase y) := by
      intro z hz; rw [mem_erase, mem_symmDiff] at hz; rw [mem_insert, mem_erase, mem_erase]
      by_cases hzx : z = x
      · exact Or.inl hzx
      · refine Or.inr ⟨hz.1, hzx, ?_⟩; rcases hz.2 with ⟨hzX, _⟩ | ⟨hzC, _⟩
        · exact hzX
        · cases b <;> simp_all
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  · have heq_t : #((X.erase x).erase y) = t := by have := her X hX; omega
    have hxb := hflag X hX heq_t
    have heq : (symmDiff X (if b then {x} else ∅)).erase y = (X.erase x).erase y := by
      ext z; simp only [mem_erase, mem_symmDiff]; cases b
      · simp only [decide_eq_false_iff_not] at hxb; by_cases hzx : z = x <;> simp [hzx, hxb]
      · simp only [decide_eq_true_eq] at hxb; by_cases hzx : z = x <;> simp [hzx, hxb]
    rw [heq, heq_t]
private lemma card_le_kleitmanStability_odd_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht1 : 1 ≤ t) (htd : 2 * t + 3 ≤ Fintype.card ι) :
    ∀ (w : ℕ) (ℱ : Finset (Finset ι)), ∑ X ∈ ℱ, #X = w →
      (∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 2 * t + 1) →
      (¬ ∃ (C : Finset ι) (i₀ : ι), ∀ X ∈ ℱ, #((symmDiff X C).erase i₀) ≤ t) →
      #ℱ ≤ 2 * (∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i) -
        (Fintype.card ι - t - 2).choose t + 1 := by
  set d := Fintype.card ι; intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro ℱ hw hdiam hnot; by_cases hlow : IsLowerSet (ℱ : Set (Finset ι))
    · exact card_le_kleitmanStability_odd_lower ht1 htd hlow hdiam hnot
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow; push Not at hlow; obtain ⟨a, ha⟩ := hlow
      have hlt : ∑ X ∈ 𝓓 a ℱ, #X < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      have hcomp_diam := symmDiff_compression_le a hdiam
      by_cases hcomp_not : ¬ ∃ (C : Finset ι) (i₀ : ι), ∀ X ∈ 𝓓 a ℱ, #((symmDiff X C).erase i₀) ≤ t
      · rw [← Down.card_compression a ℱ]; exact ih _ hlt (𝓓 a ℱ) rfl hcomp_diam hcomp_not
      · push Not at hcomp_not; obtain ⟨C, i₀, hC⟩ := hcomp_not
        have hai₀ : a ≠ i₀ := fun heq ↦ hnot ⟨C, a, fun X hX ↦ by
          subst heq; by_cases hXsh : X ∈ 𝓓 a ℱ; · exact hC X hXsh
          · obtain ⟨_, her_mem⟩ := erase_mem_compression_of_notMem hX hXsh
            have heq_er : (symmDiff X C).erase a = (symmDiff (X.erase a) C).erase a := by
              ext x; simp only [mem_erase, mem_symmDiff]; by_cases hx : x = a <;> simp [hx]
            rw [heq_er]; exact hC (X.erase a) her_mem⟩
        have haC : a ∉ C := fun haC ↦ hnot ⟨C, i₀, fun X hX ↦ by
          by_cases hXsh : X ∈ 𝓓 a ℱ; · exact hC X hXsh
          · obtain ⟨haX, her_mem⟩ := erase_mem_compression_of_notMem hX hXsh
            refine (card_le_card (fun x hx ↦ ?_)).trans (hC (X.erase a) her_mem)
            rw [mem_erase, mem_symmDiff] at hx ⊢; refine ⟨hx.1, ?_⟩; by_cases hxa : x = a
            · subst hxa; exact (hx.2.elim (fun h ↦ h.2 haC) fun h ↦ h.2 haX).elim
            · simpa [mem_erase, hxa] using hx.2⟩
        let ℱ' : Finset (Finset ι) := ℱ.image fun X ↦ symmDiff X C
        have hℱ'_card : #ℱ' = #ℱ := card_image_symmDiff_const ℱ C
        have hℱ'_diam := card_symmDiff_image_symmDiff_const (C := C) hdiam
        have hℱ'_not : ¬ ∃ (D : Finset ι) (j₀ : ι), ∀ X ∈ ℱ', #((symmDiff X D).erase j₀) ≤ t := by
          rintro ⟨D, j₀, hD⟩; apply hnot; refine ⟨symmDiff D C, j₀, fun X hX ↦ ?_⟩
          have h := hD (symmDiff X C) (mem_image_of_mem _ hX); rwa [symmDiff_assoc_comm] at h
        have hℱ'_comp : ∀ Y ∈ 𝓓 a ℱ', #(Y.erase i₀) ≤ t := by
          rw [symmDiff_image_compression_comm a C haC ℱ]
          intro Y hY; obtain ⟨X, hX, rfl⟩ := mem_image.mp hY; exact hC X hX
        have hℱ'_er : ∀ X ∈ ℱ', #((X.erase a).erase i₀) ≤ t := fun X hX ↦ by
          by_cases hXsh : X ∈ 𝓓 a ℱ'
          · exact (card_le_card (erase_subset_erase i₀ (erase_subset a X))).trans (hℱ'_comp X hXsh)
          · exact hℱ'_comp (X.erase a) (erase_mem_compression_of_notMem hX hXsh).2
        let ℱ_lt := {X ∈ ℱ' | #((X.erase a).erase i₀) < t}
        let ℱ_eq := {X ∈ ℱ' | ¬ #((X.erase a).erase i₀) < t}
        let ℱ_a (ba : Bool) := ℱ_eq.filter fun X ↦ decide (a ∈ X) = ba
        let ℱ_b (ba bi : Bool) := (ℱ_a ba).filter fun X ↦ decide (i₀ ∈ X) = bi
        have hsplit : #ℱ' = #ℱ_lt + #(ℱ_b false false) + #(ℱ_b false true) +
            #(ℱ_b true false) + #(ℱ_b true true) := by
          have h1 := card_filter_add_card_filter_not (s := ℱ') (fun X ↦ #((X.erase a).erase i₀) < t)
          have h2 := card_filter_add_card_filter_not (s := ℱ_eq) (fun X ↦ decide (a ∈ X) = true)
          have h3 := card_filter_add_card_filter_not (s := ℱ_a false)
            (fun X ↦ decide (i₀ ∈ X) = true)
          have h4 := card_filter_add_card_filter_not (s := ℱ_a true)
            (fun X ↦ decide (i₀ ∈ X) = true)
          have hf (G : Finset (Finset ι)) (q : Finset ι → Bool) :
              G.filter (fun X ↦ ¬ q X = true) = G.filter (fun X ↦ q X = false) := by ext; simp
          rw [hf] at h2 h3 h4; change #ℱ_lt + #ℱ_eq = #ℱ' at h1
          change #(ℱ_a true) + #(ℱ_a false) = #ℱ_eq at h2
          change #(ℱ_b false true) + #(ℱ_b false false) = #(ℱ_a false) at h3
          change #(ℱ_b true true) + #(ℱ_b true false) = #(ℱ_a true) at h4; omega
        have hb_mem {ba bi : Bool} {X : Finset ι} (hX : X ∈ ℱ_b ba bi) :
            X ∈ ℱ' ∧ decide (a ∈ X) = ba ∧ decide (i₀ ∈ X) = bi ∧
              #((X.erase a).erase i₀) = t := by
          obtain ⟨ha', hbi⟩ := mem_filter.mp hX; obtain ⟨heq, hba⟩ := mem_filter.mp ha'
          obtain ⟨hXℱ, _⟩ := mem_filter.mp heq
          have := hℱ'_er X hXℱ; exact ⟨hXℱ, hba, hbi, by omega⟩
        let p : ι → Prop := fun x ↦ x ≠ a ∧ x ≠ i₀; let U := {x : ι // p x}
        have hp_er (X : Finset ι) : ∀ x ∈ (X.erase a).erase i₀, p x := fun _ hx ↦
          ⟨ne_of_mem_erase (mem_of_mem_erase hx), ne_of_mem_erase hx⟩
        let proj (X : Finset ι) : Finset U := projSub p ((X.erase a).erase i₀)
        have heq_of_proj {X Y : Finset ι} (ha' : a ∈ X ↔ a ∈ Y) (hi' : i₀ ∈ X ↔ i₀ ∈ Y)
            (hp : proj X = proj Y) : X = Y := by
          have her := eq_of_projSub_eq (hp_er X) (hp_er Y) hp; ext x
          by_cases hxa : x = a; · exact hxa ▸ ha'
          · by_cases hxi : x = i₀; · exact hxi ▸ hi'
            · have hm : x ∈ (X.erase a).erase i₀ ↔ x ∈ (Y.erase a).erase i₀ := by rw [her]
              simpa [mem_erase, hxa, hxi] using hm
        have hcard_U : Fintype.card U = d - 2 := by
          rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [p, not_or] :
            U ≃ {x : ι // x ∉ ({a, i₀} : Finset ι)}), Fintype.card_subtype_compl,
            Fintype.card_coe, card_pair hai₀]
        have hℱ_lt_le : #ℱ_lt ≤ 4 * ∑ i ∈ range t, (d - 2).choose i := by
          let smallSub : Finset (Finset U) := {S : Finset U | #S < t}
          have hinj : #ℱ_lt ≤ #((univ : Finset (Bool × Bool)) ×ˢ smallSub) :=
            card_le_card_of_injOn (fun X ↦ ((decide (a ∈ X), decide (i₀ ∈ X)), proj X))
              (fun X hX ↦ mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
                by rw [card_projSub (hp_er X)]; exact (mem_filter.mp (mem_coe.mp hX)).2⟩⟩))
              (fun _ _ _ _ hXY ↦ heq_of_proj
                (decide_eq_decide.mp (congrArg (fun q ↦ q.1.1) hXY))
                (decide_eq_decide.mp (congrArg (fun q ↦ q.1.2) hXY)) (congrArg Prod.snd hXY))
          calc #ℱ_lt ≤ #((univ : Finset (Bool × Bool)) ×ˢ smallSub) := hinj
            _ = 4 * ∑ i ∈ range t, (d - 2).choose i := by
              rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
                card_filter_lt_finset, hcard_U]
        let projFam : Bool → Bool → Finset (Finset U) := fun ba bi ↦ (ℱ_b ba bi).image proj
        have hprojFam_card (ba bi : Bool) : #(projFam ba bi) = #(ℱ_b ba bi) :=
          card_image_of_injOn fun _ hX _ hY hXY ↦ by
            have hX' := (hb_mem (mem_coe.mp hX)).2; have hY' := (hb_mem (mem_coe.mp hY)).2
            exact heq_of_proj (decide_eq_decide.mp (hX'.1.trans hY'.1.symm))
              (decide_eq_decide.mp (hX'.2.1.trans hY'.2.1.symm)) hXY
        have hprojFam_sz (ba bi : Bool) : (projFam ba bi : Set (Finset U)).Sized t := fun _ hA ↦ by
          obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hA)
          rw [card_projSub (hp_er X), (hb_mem hX).2.2.2]
        have hcross_opp (ba bi : Bool) : Set.CrossIntersecting (projFam ba bi : Set (Finset U))
            (projFam (!ba) (!bi) : Set (Finset U)) := by
          intro _ hA _ hB hdisj
          obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hA)
          obtain ⟨Y, hY, rfl⟩ := mem_image.mp (mem_coe.mp hB)
          obtain ⟨hXℱ, haX, hiX, hXc⟩ := hb_mem hX; obtain ⟨hYℱ, haY, hiY, hYc⟩ := hb_mem hY
          have hdisj_er : Disjoint ((X.erase a).erase i₀) ((Y.erase a).erase i₀) :=
            (disjoint_projSub_iff (hp_er X)).mp hdisj
          have hna : ¬ (a ∈ X ↔ a ∈ Y) := fun h ↦ by
            rw [← decide_eq_decide, haX, haY] at h; cases ba <;> simp at h
          have hni : ¬ (i₀ ∈ X ↔ i₀ ∈ Y) := fun h ↦ by
            rw [← decide_eq_decide, hiX, hiY] at h; cases bi <;> simp at h
          have hsub : {a, i₀} ∪ ((X.erase a).erase i₀ ∪ (Y.erase a).erase i₀) ⊆ symmDiff X Y := by
            intro x hx; rcases mem_union.mp hx with hx2 | hxU
            · rcases mem_insert.mp hx2 with rfl | hxi
              · rw [mem_symmDiff]; tauto
              · rw [mem_singleton.mp hxi, mem_symmDiff]; tauto
            · rcases mem_union.mp hxU with hxX | hxY
              · exact mem_symmDiff.mpr (Or.inl ⟨mem_of_mem_erase (mem_of_mem_erase hxX), fun hxY ↦
                  disjoint_left.mp hdisj_er hxX (mem_erase.mpr ⟨ne_of_mem_erase hxX,
                    mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hxX), hxY⟩⟩)⟩)
              · exact mem_symmDiff.mpr (Or.inr ⟨mem_of_mem_erase (mem_of_mem_erase hxY), fun hxX ↦
                  disjoint_left.mp hdisj_er (mem_erase.mpr ⟨ne_of_mem_erase hxY,
                    mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hxY), hxX⟩⟩) hxY⟩)
          have hdisj2 : Disjoint ({a, i₀} : Finset ι)
              ((X.erase a).erase i₀ ∪ (Y.erase a).erase i₀) := disjoint_left.mpr fun x h1 h2 ↦ by
            simp only [mem_insert, mem_singleton, mem_union, mem_erase] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> contradiction
          have hge := card_le_card hsub; rw [card_union_of_disjoint hdisj2, card_pair hai₀,
            card_union_of_disjoint hdisj_er, hXc, hYc] at hge
          have hle := hℱ'_diam X hXℱ Y hYℱ; omega
        have hboth_ne : ((projFam false false).Nonempty ∧ (projFam true true).Nonempty) ∨
            ((projFam false true).Nonempty ∧ (projFam true false).Nonempty) := by
          by_contra hnone; push Not at hnone
          have hkill_a (b : Bool) (hf : projFam (!b) false = ∅) (ht' : projFam (!b) true = ∅) :
              False := by
            rw [← card_eq_zero, hprojFam_card, card_eq_zero, eq_empty_iff_forall_notMem] at hf ht'
            obtain ⟨C', hC'⟩ := exists_oddBall_of_erase_le_of_flag hℱ'_er b fun X hX _ ↦ by
              by_contra hne; have hopp := bool_eq_not_of_ne _ _ hne
              have hmem : X ∈ ℱ_eq := mem_filter.mpr ⟨hX, by omega⟩; cases hi : decide (i₀ ∈ X)
              · exact hf X (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, hopp⟩, hi⟩)
              · exact ht' X (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, hopp⟩, hi⟩)
            exact hℱ'_not ⟨C', i₀, hC'⟩
          have hkill_i (b : Bool) (hf : projFam false (!b) = ∅) (ht' : projFam true (!b) = ∅) :
              False := by
            rw [← card_eq_zero, hprojFam_card, card_eq_zero, eq_empty_iff_forall_notMem] at hf ht'
            have hsw (X : Finset ι) : (X.erase i₀).erase a = (X.erase a).erase i₀ := by
              ext x; simp only [mem_erase]; tauto
            obtain ⟨C', hC'⟩ := exists_oddBall_of_erase_le_of_flag
              (fun X hX ↦ (hsw X) ▸ hℱ'_er X hX) b fun X hX hc ↦ by
                rw [hsw] at hc; by_contra hne; have hopp := bool_eq_not_of_ne _ _ hne
                have hmem : X ∈ ℱ_eq := mem_filter.mpr ⟨hX, by omega⟩; cases ha' : decide (a ∈ X)
                · exact hf X (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, ha'⟩, hopp⟩)
                · exact ht' X (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, ha'⟩, hopp⟩)
            exact hℱ'_not ⟨C', a, hC'⟩
          rcases eq_empty_or_nonempty (projFam false false) with h00 | h00ne
          · rcases eq_empty_or_nonempty (projFam false true) with h01 | h01ne
            · exact hkill_a true h00 h01
            · exact hkill_i true h00 (hnone.2 h01ne)
          · rcases eq_empty_or_nonempty (projFam false true) with h01 | h01ne
            · exact hkill_i false h01 (hnone.1 h00ne)
            · exact hkill_a false (hnone.2 h01ne) (hnone.1 h00ne)
        have hpair_all (ba bi : Bool) : #(projFam ba bi) + #(projFam (!ba) (!bi)) ≤
            (d - 2).choose t := by
          simpa [hcard_U] using card_add_card_le_choose_of_crossIntersecting_le_left_univ
            (α := U) (a := t) (b := t) le_rfl (by rw [hcard_U]; omega) (hprojFam_sz ba bi)
            (hprojFam_sz (!ba) (!bi)) (hcross_opp ba bi)
        have hsum_four : #(ℱ_b false false) + #(ℱ_b false true) + #(ℱ_b true false) +
            #(ℱ_b true true) ≤ 2 * (d - 2).choose t - (d - t - 2).choose t + 1 := by
          have hle_c : (d - t - 2).choose t ≤ (d - 2).choose t := Nat.choose_le_choose t (by omega)
          rcases hboth_ne with ⟨h0ne, h1ne⟩ | ⟨h0ne, h1ne⟩
          · have h1 := card_add_card_le_of_sized_crossIntersecting (α := U) (r := t) ht1
              (by rw [hcard_U]; omega) h0ne h1ne (hprojFam_sz false false) (hprojFam_sz true true)
              (hcross_opp false false)
            have h2 := hpair_all false true
            rw [hprojFam_card, hprojFam_card, hcard_U, show d - 2 - t = d - t - 2 by omega] at h1
            rw [hprojFam_card, hprojFam_card] at h2; simp only [Bool.not_false, Bool.not_true] at h2
            omega
          · have h1 := card_add_card_le_of_sized_crossIntersecting (α := U) (r := t) ht1
              (by rw [hcard_U]; omega) h0ne h1ne (hprojFam_sz false true) (hprojFam_sz true false)
              (hcross_opp false true)
            have h2 := hpair_all false false
            rw [hprojFam_card, hprojFam_card, hcard_U, show d - 2 - t = d - t - 2 by omega] at h1
            rw [hprojFam_card, hprojFam_card] at h2; simp only [Bool.not_false] at h2; omega
        have hpas := two_mul_sum_range_add_choose (d - 2) t
        rw [show d - 2 + 1 = d - 1 by omega] at hpas
        have hle_choose : (d - t - 2).choose t ≤ 2 * (d - 2).choose t :=
          (Nat.choose_le_choose t (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
        dsimp only [d] at *; omega
end StabilityHelpers

/-- **Frankl's Stability Theorem for Kleitman's Theorem (even case, set-family form)**: if
`2 * t + 2 ≤ Fintype.card ι`, pairwise `#(symmDiff X Y) ≤ 2 * t`, and `ℱ` lies in no radius-`t`
ball, then `#ℱ ≤ ∑ i ∈ range (t + 1), (Fintype.card ι).choose i -
(Fintype.card ι - t - 1).choose t + 1`. -/
theorem card_le_kleitmanStability_even_of_card_symmDiff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : 2 * t + 2 ≤ Fintype.card ι) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 2 * t)
    (hnot : ¬ ∃ C : Finset ι, ∀ X ∈ ℱ, #(symmDiff X C) ≤ t) :
    #ℱ ≤ (∑ i ∈ range (t + 1), (Fintype.card ι).choose i) -
      (Fintype.card ι - t - 1).choose t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exfalso; apply hnot; rcases eq_empty_or_nonempty ℱ with rfl | ⟨X₀, hX₀⟩
    · exact ⟨∅, fun _ h ↦ (notMem_empty _ h).elim⟩
    · exact ⟨X₀, fun X hX ↦ by simpa using hℱ X hX X₀ hX₀⟩
  · exact card_le_kleitmanStability_even_aux ht1 ht (∑ X ∈ ℱ, #X) ℱ rfl hℱ hnot

/-- **Frankl's Stability Theorem for Kleitman's Theorem (odd case, set-family form)**: if
`2 * t + 3 ≤ Fintype.card ι`, pairwise `#(symmDiff X Y) ≤ 2 * t + 1`, and `ℱ` lies in no radius-`t`
odd cylinder, then `#ℱ ≤ 2 * ∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i -
(Fintype.card ι - t - 2).choose t + 1`. -/
theorem card_le_kleitmanStability_odd_of_card_symmDiff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : 2 * t + 3 ≤ Fintype.card ι) {ℱ : Finset (Finset ι)}
    (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 2 * t + 1)
    (hnot : ¬ ∃ (C : Finset ι) (i₀ : ι), ∀ X ∈ ℱ, #((symmDiff X C).erase i₀) ≤ t) :
    #ℱ ≤ 2 * (∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i) -
      (Fintype.card ι - t - 2).choose t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exfalso; apply hnot; simp only [mul_zero, zero_add] at hℱ; by_cases hcard : #ℱ ≤ 1
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      rcases eq_empty_or_nonempty ℱ with rfl | ⟨X₀, hX₀⟩
      · exact ⟨∅, i₀, fun _ h ↦ (notMem_empty _ h).elim⟩
      · exact ⟨X₀, i₀, fun X hX ↦ by simp [card_le_one.mp hcard X hX X₀ hX₀]⟩
    · exact ne_of_card_symmDiff_le_one hℱ (by omega)
  · exact card_le_kleitmanStability_odd_aux ht1 ht (∑ X ∈ ℱ, #X) ℱ rfl hℱ hnot

/-- **Frankl's Stability Theorem for Kleitman's Theorem (2017, even case)**: for
`2 * t + 2 ≤ Fintype.card ι`, diameter-`2 * t` codes in no `hammingBall c t` satisfy
`#A ≤ ∑ i ∈ range (t + 1), (Fintype.card ι).choose i - (Fintype.card ι - t - 1).choose t + 1`. -/
theorem card_le_kleitmanStability_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : 2 * t + 2 ≤ Fintype.card ι) {A : Finset (ι → Bool)}
    (hA : ∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2 * t)
    (hnot : ¬ ∃ c : ι → Bool, A ⊆ hammingBall c t) :
    #A ≤ (∑ i ∈ range (t + 1), (Fintype.card ι).choose i) -
      (Fintype.card ι - t - 1).choose t + 1 := by
  rw [← card_image_boolSupport A]; refine card_le_kleitmanStability_even_of_card_symmDiff_le ht
    (card_symmDiff_image_boolSupport_le hA) fun ⟨C, hC⟩ ↦ hnot ⟨boolIndicator C, fun v hv ↦ ?_⟩
  rw [mem_hammingBall, hammingDist_eq_card_symmDiff_boolSupport, boolSupport_boolIndicator,
    symmDiff_comm]; exact hC (boolSupport v) (mem_image_of_mem _ hv)

/-- **Frankl's Stability Theorem for Kleitman's Theorem (2017, odd case)**: for
`2 * t + 3 ≤ Fintype.card ι`, diameter-`(2 * t + 1)` codes in no `kleitmanOddBall c i₀ t` satisfy
`#A ≤ 2 * ∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i -
(Fintype.card ι - t - 2).choose t + 1`. -/
theorem card_le_kleitmanStability_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : 2 * t + 3 ≤ Fintype.card ι) {A : Finset (ι → Bool)}
    (hA : ∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2 * t + 1)
    (hnot : ¬ ∃ (c : ι → Bool) (i₀ : ι), A ⊆ kleitmanOddBall c i₀ t) :
    #A ≤ 2 * (∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i) -
      (Fintype.card ι - t - 2).choose t + 1 := by
  rw [← card_image_boolSupport A]; refine card_le_kleitmanStability_odd_of_card_symmDiff_le ht
    (card_symmDiff_image_boolSupport_le hA) fun ⟨C, i₀, hC⟩ ↦
      hnot ⟨boolIndicator C, i₀, fun v hv ↦ ?_⟩
  rw [mem_kleitmanOddBall, ← erase_symmDiff_boolSupport_eq_filter, boolSupport_boolIndicator,
    symmDiff_comm]; exact hC (boolSupport v) (mem_image_of_mem _ hv)

/-- Contrapositive stability form (even diameter): any diameter-`2 * t` code exceeding Frankl's
even stability bound is contained in a Kleitman configuration. -/
theorem isContainedInKleitmanConfig_of_kleitmanStability_even_lt_card {ι : Type*} [Fintype ι]
    [DecidableEq ι] {t : ℕ} (ht : 2 * t + 2 ≤ Fintype.card ι) {A : Finset (ι → Bool)}
    (hA : ∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2 * t)
    (hgt : (∑ i ∈ range (t + 1), (Fintype.card ι).choose i) -
      (Fintype.card ι - t - 1).choose t + 1 < #A) :
    IsContainedInKleitmanConfig (2 * t) A := by
  rw [isContainedInKleitmanConfig_two_mul]; by_contra hnot
  exact hgt.not_ge (card_le_kleitmanStability_even ht hA hnot)

/-- Contrapositive stability form (odd diameter): any diameter-`(2 * t + 1)` code exceeding
Frankl's odd stability bound is contained in a Kleitman configuration. -/
theorem isContainedInKleitmanConfig_of_kleitmanStability_odd_lt_card {ι : Type*} [Fintype ι]
    [DecidableEq ι] {t : ℕ} (ht : 2 * t + 3 ≤ Fintype.card ι) {A : Finset (ι → Bool)}
    (hA : ∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2 * t + 1)
    (hgt : 2 * (∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i) -
      (Fintype.card ι - t - 2).choose t + 1 < #A) :
    IsContainedInKleitmanConfig (2 * t + 1) A := by
  rw [isContainedInKleitmanConfig_two_mul_add_one]; by_contra hnot
  exact hgt.not_ge (card_le_kleitmanStability_odd ht hA hnot)
end FranklStability

/-! ### 4. Parametric attainment and `[Nontrivial]` sharpness witnesses -/

section AttainmentAndWitnesses
private lemma boolIndicator_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {k : ℕ} (hdiam : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ k) :
    #(ℱ.image boolIndicator) = #ℱ ∧
      ∀ u ∈ ℱ.image boolIndicator, ∀ v ∈ ℱ.image boolIndicator, hammingDist u v ≤ k := by
  refine ⟨card_image_of_injOn fun X _ Y _ h ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have := congrArg boolSupport h; simpa [boolSupport_boolIndicator] using this
  · obtain ⟨X, hX, rfl⟩ := mem_image.mp hu; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hv
    rw [hammingDist_boolIndicator]; exact hdiam X hX Y hY

/-- Parametric exact attainment of Kleitman's bound for every `k < Fintype.card ι`. -/
theorem exists_hammingDist_le_card_eq_kleitmanBallBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k < Fintype.card ι) :
    ∃ A : Finset (ι → Bool), (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ k) ∧
      IsContainedInKleitmanConfig k A ∧ #A = kleitmanBallBound (Fintype.card ι) k := by
  let c : ι → Bool := fun _ ↦ false; rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> subst ht
  · rw [← two_mul]
    exact ⟨hammingBall c t, fun _ hu _ hv ↦ hammingDist_le_of_mem_hammingBall hu hv,
      isContainedInKleitmanConfig_hammingBall c t,
      by rw [card_hammingBall, kleitmanBallBound_two_mul]⟩
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    exact ⟨kleitmanOddBall c i₀ t, fun _ hu _ hv ↦ hammingDist_le_of_mem_kleitmanOddBall hu hv,
      isContainedInKleitmanConfig_kleitmanOddBall c i₀ t,
      by rw [card_kleitmanOddBall, kleitmanBallBound_two_mul_add_one]⟩

/-- Parametric exact attainment of Frankl's even stability bound (`1 ≤ t`, `2 * t + 2 ≤ d`). -/
theorem exists_kleitmanStability_even_attains_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht1 : 1 ≤ t) (htd : 2 * t + 2 ≤ Fintype.card ι) :
    ∃ A : Finset (ι → Bool), (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2 * t) ∧
      (¬ ∃ c : ι → Bool, A ⊆ hammingBall c t) ∧
      #A = (∑ i ∈ range (t + 1), (Fintype.card ι).choose i) -
        (Fintype.card ι - t - 1).choose t + 1 := by
  set d := Fintype.card ι
  obtain ⟨E, -, hE⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by rw [card_univ]; omega :
    t + 1 ≤ #(univ : Finset ι))
  let ℱ₀ : Finset (Finset ι) := {X : Finset ι | #X < t}
  let ℱ₁ : Finset (Finset ι) := ((univ : Finset ι).powersetCard t).filter fun X ↦ ¬ Disjoint X E
  let ℱ : Finset (Finset ι) := insert E (ℱ₀ ∪ ℱ₁)
  have hdiam : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 2 * t := by
    have hsz : ∀ X ∈ ℱ₀ ∪ ℱ₁, #X ≤ t := fun _ hX ↦ (mem_union.mp hX).elim
      (fun h0 ↦ Nat.le_of_lt (mem_filter.mp h0).2)
      (fun h1 ↦ (mem_powersetCard.mp (mem_filter.mp h1).1).2.le)
    have hE_meet : ∀ X ∈ ℱ₀ ∪ ℱ₁, #(symmDiff X E) ≤ 2 * t := fun X hX ↦ by
      rcases mem_union.mp hX with hX0 | hX1
      · have := (mem_filter.mp hX0).2
        exact (card_le_card symmDiff_subset_union).trans ((card_union_le X E).trans (by omega))
      · obtain ⟨hXpc, hnd⟩ := mem_filter.mp hX1; obtain ⟨e, heX, heE⟩ := not_disjoint_iff.mp hnd
        have := (mem_powersetCard.mp hXpc).2
        have : 1 ≤ #(X ∩ E) := card_pos.mpr ⟨e, mem_inter.mpr ⟨heX, heE⟩⟩
        have := card_symmDiff_add_two_mul_card_inter X E; omega
    intro X hX Y hY; rcases mem_insert.mp hX with rfl | hX' <;>
      rcases mem_insert.mp hY with rfl | hY'
    · simp
    · rw [symmDiff_comm]; exact hE_meet Y hY'
    · exact hE_meet X hX'
    · exact (card_le_card symmDiff_subset_union).trans ((card_union_le X Y).trans
        (Nat.add_le_add (hsz X hX') (hsz Y hY') |>.trans_eq (two_mul t).symm))
  have hnot : ¬ ∃ C : Finset ι, ∀ X ∈ ℱ, #(symmDiff X C) ≤ t := by
    rintro ⟨C, hC⟩
    have hC_le := hC ∅ (mem_insert_of_mem (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _, Nat.lt_of_succ_le ht1⟩)))
    rw [empty_symmDiff_left] at hC_le; have hEC := hC E (mem_insert_self _ _)
    have := card_symmDiff_add_two_mul_card_inter E C
    have := card_le_card (inter_subset_right : E ∩ C ⊆ C)
    obtain ⟨e, he⟩ := card_pos.mp (by have := card_sdiff_add_card_inter E C; omega : 0 < #(E \ C))
    rw [mem_sdiff] at he; obtain ⟨S, hSsub, hSc⟩ := exists_subset_card_eq (by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]; have := card_insert_le e C; omega :
      t - 1 ≤ #(univ \ insert e C))
    let X := insert e S; have heS : e ∉ S := fun h ↦
      (mem_sdiff.mp (hSsub h)).2 (mem_insert_self _ _)
    have hXc : #X = t := by rw [card_insert_of_notMem heS, hSc]; omega
    have hdisj : Disjoint X C := disjoint_left.mpr fun _ hx hxC ↦ (mem_insert.mp hx).elim
      (fun h ↦ he.2 (h ▸ hxC)) (fun h ↦ (mem_sdiff.mp (hSsub h)).2 (mem_insert_of_mem hxC))
    have hXC := hC X (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard_univ.mpr hXc, not_disjoint_iff.mpr ⟨e, mem_insert_self _ _, he.1⟩⟩)))
    rw [symmDiff_eq_union hdisj, card_union_of_disjoint hdisj, hXc] at hXC; omega
  have hcard_ℱ : #ℱ = (∑ i ∈ range (t + 1), d.choose i) - (d - t - 1).choose t + 1 := by
    have hE_not : E ∉ ℱ₀ ∪ ℱ₁ := fun h ↦ (mem_union.mp h).elim
      (fun h0 ↦ by have := (mem_filter.mp h0).2; omega)
      (fun h1 ↦ by have := (mem_powersetCard.mp (mem_filter.mp h1).1).2; omega)
    have hdisj : Disjoint ℱ₀ ℱ₁ := disjoint_left.mpr fun _ h0 h1 ↦ by
      have := (mem_filter.mp h0).2; have := (mem_powersetCard.mp (mem_filter.mp h1).1).2; omega
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset ι).powersetCard t)
      (fun X ↦ Disjoint X E)
    have htot : #((univ : Finset ι).powersetCard t) = d.choose t := by rw [card_powersetCard,
      card_univ]
    have hdisj_eq : #{X ∈ (univ : Finset ι).powersetCard t | Disjoint X E} =
        (d - t - 1).choose t := by
      rw [show {X ∈ (univ : Finset ι).powersetCard t | Disjoint X E} =
          ((univ : Finset ι) \ E).powersetCard t by
        ext X; simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]; tauto,
        card_powersetCard, card_sdiff_of_subset (subset_univ E), card_univ, hE,
        show Fintype.card ι - (t + 1) = d - t - 1 by dsimp only [d]; omega]
    have hℱ₁_eq : #ℱ₁ = d.choose t - (d - t - 1).choose t := by
      change #{X ∈ (univ : Finset ι).powersetCard t | ¬ Disjoint X E} = _; omega
    have hle_c : (d - t - 1).choose t ≤ d.choose t := Nat.choose_le_choose t (by omega)
    rw [card_insert_of_notMem hE_not, card_union_of_disjoint hdisj, card_filter_lt_finset, hℱ₁_eq,
      sum_range_succ (fun i ↦ d.choose i) t]; dsimp only [d] at *; omega
  obtain ⟨hA_card, hA_diam⟩ := boolIndicator_transfer hdiam
  refine ⟨ℱ.image boolIndicator, hA_diam, fun ⟨c, hc⟩ ↦ hnot ⟨boolSupport c, fun X hX ↦ ?_⟩,
    hA_card.trans hcard_ℱ⟩
  have := mem_hammingBall.mp (hc (mem_image_of_mem _ hX))
  rwa [hammingDist_eq_card_symmDiff_boolSupport, boolSupport_boolIndicator, symmDiff_comm] at this

/-- Parametric exact attainment of Frankl's odd stability bound (`1 ≤ t`, `2 * t + 3 ≤ d`). -/
theorem exists_kleitmanStability_odd_attains_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht1 : 1 ≤ t) (htd : 2 * t + 3 ≤ Fintype.card ι) :
    ∃ A : Finset (ι → Bool), (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2 * t + 1) ∧
      (¬ ∃ (c : ι → Bool) (i₀ : ι), A ⊆ kleitmanOddBall c i₀ t) ∧
      #A = 2 * (∑ i ∈ range (t + 1), (Fintype.card ι - 1).choose i) -
        (Fintype.card ι - t - 2).choose t + 1 := by
  set d := Fintype.card ι; obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < d)
  obtain ⟨E, hEsub, hE⟩ := exists_subset_card_eq (by
    rw [card_erase_of_mem (mem_univ x₀), card_univ]; omega : t + 1 ≤ #((univ : Finset ι).erase x₀))
  have hx₀E : x₀ ∉ E := fun h ↦ notMem_erase x₀ univ (hEsub h)
  let ℱ₀ : Finset (Finset ι) := {X : Finset ι | #X ≤ t}
  let ℋ := hiltonMilnerFamily x₀ E; let ℱ := ℱ₀ ∪ ℋ
  have hℋ_sz : (ℋ : Set (Finset ι)).Sized (t + 1) := hE ▸ sized_hiltonMilnerFamily x₀ E
  have hℋ_int : (ℋ : Set (Finset ι)).Intersecting := intersecting_hiltonMilnerFamily (by omega)
  have hℋ_ns : ¬ Set.IsStarFamily (ℋ : Set (Finset ι)) :=
    not_isStarFamily_hiltonMilnerFamily (by omega : 2 ≤ #E) hx₀E
  have hdiam : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ 2 * t + 1 := fun X hX Y hY ↦ by
    rcases mem_union.mp hX with hX0 | hX1 <;> rcases mem_union.mp hY with hY0 | hY1
    · have := (mem_filter.mp hX0).2; have := (mem_filter.mp hY0).2
      exact (card_le_card symmDiff_subset_union).trans ((card_union_le X Y).trans (by omega))
    · have := (mem_filter.mp hX0).2; have := hℋ_sz hY1
      exact (card_le_card symmDiff_subset_union).trans ((card_union_le X Y).trans (by omega))
    · have := hℋ_sz hX1; have := (mem_filter.mp hY0).2
      exact (card_le_card symmDiff_subset_union).trans ((card_union_le X Y).trans (by omega))
    · have : 1 ≤ #(X ∩ Y) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hℋ_int hX1 hY1))
      have := hℋ_sz hX1; have := hℋ_sz hY1; have := card_symmDiff_add_two_mul_card_inter X Y; omega
  have hnot : ¬ ∃ (C : Finset ι) (i₀ : ι), ∀ X ∈ ℱ, #((symmDiff X C).erase i₀) ≤ t := by
    rintro ⟨C, i₀, hC⟩; by_cases hC0 : #(C.erase i₀) = 0
    · apply hℋ_ns; refine ⟨i₀, fun Y hY ↦ ?_⟩
      have hY_le := hC Y (mem_union_right _ (mem_coe.mp hY))
      have hsub : C ⊆ {i₀} := fun x hx ↦ mem_singleton.mpr (by
        by_contra hxi; have := card_pos.mpr ⟨x, mem_erase.mpr ⟨hxi, hx⟩⟩; omega)
      have heq_er : (symmDiff Y C).erase i₀ = Y.erase i₀ := by
        ext x; simp only [mem_erase, mem_symmDiff]; by_cases hxi : x = i₀; · subst hxi; simp
        · have hxC : x ∉ C := fun hx ↦ hxi (mem_singleton.mp (hsub hx)); simp [hxi, hxC]
      rw [heq_er] at hY_le; have := hℋ_sz hY; by_contra hi₀Y
      rw [erase_eq_of_notMem hi₀Y] at hY_le; omega
    · by_cases hC_gt : t + 1 ≤ #(C.erase i₀)
      · have := hC ∅ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Nat.zero_le t⟩))
        rw [empty_symmDiff_left] at this; omega
      · obtain ⟨X, hXsub, hXc⟩ := exists_subset_card_eq (by
          have hsub : (univ.erase i₀) ∩ C = C.erase i₀ := by ext x; simp
          have hcs := card_sdiff_add_card_inter (univ.erase i₀) C
          rw [hsub, card_erase_of_mem (mem_univ i₀), card_univ] at hcs; omega :
          t ≤ #((univ.erase i₀) \ C))
        have hXC := hC X (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hXc.le⟩))
        have heq_er : (symmDiff X C).erase i₀ = X ∪ C.erase i₀ := by
          ext x; simp only [mem_erase, mem_symmDiff, mem_union]; constructor
          · rintro ⟨hxi, ⟨hxX, _⟩ | ⟨hxC, _⟩⟩; exacts [Or.inl hxX, Or.inr ⟨hxi, hxC⟩]
          · rintro (hxX | ⟨hxi, hxC⟩)
            · have hx := mem_sdiff.mp (hXsub hxX); exact ⟨ne_of_mem_erase hx.1, Or.inl ⟨hxX, hx.2⟩⟩
            · refine ⟨hxi, Or.inr ⟨hxC, fun hxX ↦ (mem_sdiff.mp (hXsub hxX)).2 hxC⟩⟩
        have hdisj : Disjoint X (C.erase i₀) := disjoint_left.mpr fun _ hxX hxC ↦
          (mem_sdiff.mp (hXsub hxX)).2 (mem_of_mem_erase hxC)
        rw [heq_er, card_union_of_disjoint hdisj, hXc] at hXC; omega
  have hcard_ℱ : #ℱ = 2 * (∑ i ∈ range (t + 1), (d - 1).choose i) - (d - t - 2).choose t + 1 := by
    have hdisj : Disjoint ℱ₀ ℋ := disjoint_left.mpr fun _ h0 h1 ↦ by
      have := (mem_filter.mp h0).2; have := hℋ_sz h1; omega
    have hℱ₀_eq : ℱ₀ = ({X : Finset ι | #X < t + 1} : Finset (Finset ι)) := by
      ext X; simp only [ℱ₀, mem_filter, mem_univ, true_and]; omega
    have hcard_ℋ := card_hiltonMilnerFamily (by omega : 1 ≤ #E) hx₀E
    rw [hE, Nat.add_sub_cancel, show d - (t + 1) - 1 = d - t - 2 by omega] at hcard_ℋ
    have hpas := two_mul_sum_choose_add_choose (d - 1) t; rw [show d - 1 + 1 = d by omega] at hpas
    have hle_c : (d - t - 2).choose t ≤ (d - 1).choose t := Nat.choose_le_choose t (by omega)
    rw [card_union_of_disjoint hdisj, hℱ₀_eq, card_filter_lt_finset, hcard_ℋ]
    dsimp only [d] at *; omega
  obtain ⟨hA_card, hA_diam⟩ := boolIndicator_transfer hdiam
  refine ⟨ℱ.image boolIndicator, hA_diam, fun ⟨c, i₀, hc⟩ ↦ hnot ⟨boolSupport c, i₀, ?_⟩,
    hA_card.trans hcard_ℱ⟩
  intro X hX; have := mem_kleitmanOddBall.mp (hc (mem_image_of_mem _ hX))
  rwa [← erase_symmDiff_boolSupport_eq_filter, boolSupport_boolIndicator, symmDiff_comm] at this

/-- Concrete `[Nontrivial]` sharpness witness for Kleitman's theorem (`Fin 4`, `k = 2`). -/
private theorem exists_kleitman_witness_fin_four :
    let c : Fin 4 → Bool := fun _ ↦ false; let A := hammingBall c 1
    Nontrivial (Fin 4) ∧ (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2) ∧
      ¬ (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 1) ∧
      #A = kleitmanBallBound (Fintype.card (Fin 4)) 2 ∧ #A = 5 := by
  dsimp only; have hc : #(hammingBall (fun _ : Fin 4 ↦ false) 1) = 5 := by
    rw [card_hammingBall, Fintype.card_fin]; decide
  have hb : kleitmanBallBound (Fintype.card (Fin 4)) 2 = 5 := by
    rw [Fintype.card_fin, kleitmanBallBound_two_mul 4 1]; decide
  refine ⟨inferInstance, fun _ hu _ hv ↦ hammingDist_le_of_mem_hammingBall hu hv,
    fun h1 ↦ ?_, hc.trans hb.symm, hc⟩
  have h := h1 (fun i ↦ decide (i = 0)) (by decide) (fun i ↦ decide (i = 1)) (by decide)
  revert h; decide
/-- Concrete `[Nontrivial]` sharpness witness for Kleitman's theorem (`Fin 5`, `k = 3`). -/
private theorem exists_kleitman_witness_fin_five :
    let c : Fin 5 → Bool := fun _ ↦ false; let A := kleitmanOddBall c 0 1
    Nontrivial (Fin 5) ∧ (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 3) ∧
      ¬ (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2) ∧
      #A = kleitmanBallBound (Fintype.card (Fin 5)) 3 ∧ #A = 10 := by
  dsimp only; have hc : #(kleitmanOddBall (fun _ : Fin 5 ↦ false) 0 1) = 10 := by
    rw [card_kleitmanOddBall, Fintype.card_fin]; decide
  have hb : kleitmanBallBound (Fintype.card (Fin 5)) 3 = 10 := by
    rw [Fintype.card_fin, kleitmanBallBound_two_mul_add_one 5 1]; decide
  refine ⟨inferInstance, fun _ hu _ hv ↦ hammingDist_le_of_mem_kleitmanOddBall hu hv,
    fun h2 ↦ ?_, hc.trans hb.symm, hc⟩
  have h := h2 (fun i ↦ decide (i = 0 ∨ i = 1)) (by decide) (fun i ↦ decide (i = 2)) (by decide)
  revert h; decide
/-- `[Nontrivial]` threshold counterexample on `Fin 4` (`#univ = 16 > 11 = kleitmanBallBound 4 4`).
-/
theorem exists_kleitman_threshold_counterexample_fin_four :
    let A : Finset (Fin 4 → Bool) := univ
    Nontrivial (Fin 4) ∧ (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 4) ∧
      kleitmanBallBound (Fintype.card (Fin 4)) 4 < #A := by
  dsimp only; have hcard : #(univ : Finset (Fin 4 → Bool)) = 16 := by decide
  have hb : kleitmanBallBound (Fintype.card (Fin 4)) 4 = 11 := by
    rw [Fintype.card_fin, kleitmanBallBound_two_mul 4 2]; decide
  exact ⟨inferInstance, fun u _ v _ ↦ by
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := u) (y := v)), by omega⟩
/-- Concrete `[Nontrivial]` sharpness witness for Frankl's even stability (`Fin 4`, `t = 1`). -/
private theorem exists_kleitmanStability_witness_fin_four : Nontrivial (Fin 4) ∧
    ∃ A : Finset (Fin 4 → Bool), (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 2) ∧
      (¬ ∃ c : Fin 4 → Bool, A ⊆ hammingBall c 1) ∧
      #A = (∑ i ∈ range 2, (Fintype.card (Fin 4)).choose i) -
        (Fintype.card (Fin 4) - 1 - 1).choose 1 + 1 ∧ #A = 4 := by
  obtain ⟨A, hd, hn, hc⟩ := exists_kleitmanStability_even_attains_bound (ι := Fin 4) le_rfl
    (by decide)
  exact ⟨inferInstance, A, hd, hn, hc, hc.trans (by rw [Fintype.card_fin]; decide)⟩
/-- Concrete `[Nontrivial]` sharpness witness for Frankl's odd stability (`Fin 5`, `t = 1`). -/
private theorem exists_kleitmanStability_witness_fin_five : Nontrivial (Fin 5) ∧
    ∃ A : Finset (Fin 5 → Bool), (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 3) ∧
      (¬ ∃ (c : Fin 5 → Bool) (i₀ : Fin 5), A ⊆ kleitmanOddBall c i₀ 1) ∧
      #A = 2 * (∑ i ∈ range 2, (Fintype.card (Fin 5) - 1).choose i) -
        (Fintype.card (Fin 5) - 1 - 2).choose 1 + 1 ∧ #A = 9 := by
  obtain ⟨A, hd, hn, hc⟩ := exists_kleitmanStability_odd_attains_bound (ι := Fin 5) le_rfl
    (by decide)
  exact ⟨inferInstance, A, hd, hn, hc, hc.trans (by rw [Fintype.card_fin]; decide)⟩
/-- `[Nontrivial]` threshold counterexample on `Fin 3` (`#univ = 8 > 7`) for odd stability. -/
theorem exists_kleitmanStability_odd_counterexample_fin_three :
    let A : Finset (Fin 3 → Bool) := univ
    Nontrivial (Fin 3) ∧ (∀ u ∈ A, ∀ v ∈ A, hammingDist u v ≤ 3) ∧
      (¬ ∃ (c : Fin 3 → Bool) (i₀ : Fin 3), A ⊆ kleitmanOddBall c i₀ 1) ∧
      2 * (∑ i ∈ range 2, (Fintype.card (Fin 3) - 1).choose i) -
        (Fintype.card (Fin 3) - 1 - 2).choose 1 + 1 < #A := by
  dsimp only; refine ⟨inferInstance, fun u _ v _ ↦ by
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := u) (y := v)), ?_, ?_⟩
  · rintro ⟨c, i₀, hc⟩; have hle := card_le_card hc
    rw [card_kleitmanOddBall, card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_bool,
      Fintype.card_fin] at hle
    have h6 : 2 * ∑ i ∈ range (1 + 1), (3 - 1).choose i = 6 := by decide
    omega
  · rw [card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_bool, Fintype.card_fin]
    decide
end AttainmentAndWitnesses
end Finset
end
