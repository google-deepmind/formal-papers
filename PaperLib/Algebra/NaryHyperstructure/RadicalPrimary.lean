module

public import PaperLib.Algebra.NaryHyperstructure.Expansion
public import Mathlib.RingTheory.Ideal.IsPrimary

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import PaperLib.Algebra.NaryHyperstructure.Examples
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Radical, `n`-ary Primary, `N`-Hyperideals, and `δ`-Primary Hyperideals

This module develops radical, primary, `N`-hyperideal, and `δ`-primary theory for commutative
Krasner `(m, n)`-hyperrings on top of `PaperLib.Algebra.NaryHyperstructure.Expansion` under
standard Lean axioms:

1. **Radical hyperideal (`NaryHyperideal.radical`)**: intersection of all `n`-ary prime hyperideals
   containing `A`, Krull-Zorn power and iterated `iterNmul` characterizations, two-branch `n`-ary
   form, meet preservation (`radical_inf`), radical expansion `HyperidealExpansion.rad` with
   idempotence (`rad_comp_rad`) and intersection preservation (`isIntersectionPreserving_rad`),
   and automatic homomorphism compatibility (`isCompatHom_rad`).
2. **`n`-ary primary hyperideals (`NaryHyperideal.IsPrimary`)**: canonical `∀ i` / binary `nmulBin`
   primary hyperideals, prime-implies-primary (`IsPrime.isPrimary`), and primality of the radical
   (`isPrime_radical_of_isPrimary`).
3. **`n`-ary `N`-hyperideals and `δ`-primary hyperideals (`NaryHyperideal.IsNHyperideal`,
   `NaryHyperideal.IsDeltaPrimary`)**: hyperideals defined relative to the nilradical
   `(⊥).radical` and to an arbitrary expansion `δ`, full `δ`-primary calculus (`isDeltaPrimary_iff`,
   `isDeltaPrimary_iff_nmulBin`, `IsDeltaPrimary.nmulBin_mem`, `isDeltaPrimary_top_iff`,
   `IsDeltaPrimary.mono_expansion`, `IsPrime.isDeltaPrimary`), and specialization to prime and
   primary hyperideals at `δ = id` and `δ = rad`.
4. **Discrete correspondence and witnesses**: `DiscreteHyper.idealOrderIso_radical` and
   `DiscreteHyper.idealOrderIso_isPrimary_iff`, separating witnesses for primary-not-prime
   (`DiscreteHyper ℤ`) and `N`-hyperideal-not-prime (`DiscreteHyper (ZMod 4)`), and a genuinely
   multivalued `rad`-primary-not-`id`-primary witness on `NatSignHyper` for all `m, n ≥ 2`.

## Main definitions

- `NaryHyper.NaryHyperideal.radical`: intersection of all `n`-ary prime hyperideals containing `A`.
- `NaryHyper.HyperidealExpansion.rad`: radical hyperideal expansion `δ₁(A) = A.radical`.
- `NaryHyper.NaryHyperideal.IsPrimary`: `n`-ary primary hyperideals.
- `NaryHyper.NaryHyperideal.IsNHyperideal`: `n`-ary `N`-hyperideals relative to `(⊥).radical`.
- `NaryHyper.NaryHyperideal.IsDeltaPrimary`: `n`-ary `δ`-primary hyperideals for an expansion `δ`.

## Main results

- `NaryHyper.NaryHyperideal.mem_radical_iff_exists_nmulPow`,
  `NaryHyper.NaryHyperideal.mem_radical_iff_exists_iterNmul`,
  `NaryHyper.NaryHyperideal.mem_radical_iff_nary`, `NaryHyper.NaryHyperideal.le_radical`,
  `NaryHyper.NaryHyperideal.radical_idem`, `NaryHyper.NaryHyperideal.radical_inf`
- `NaryHyper.HyperidealExpansion.rad_apply`, `NaryHyper.HyperidealExpansion.rad_comp_rad`,
  `NaryHyper.HyperidealExpansion.isIntersectionPreserving_rad`,
  `NaryHyper.HyperidealExpansion.isCompatHom_rad`
- `NaryHyper.NaryHyperideal.isPrimary_iff_nmulBin`, `NaryHyper.NaryHyperideal.IsPrime.isPrimary`,
  `NaryHyper.NaryHyperideal.isPrime_radical_of_isPrimary`
- `NaryHyper.NaryHyperideal.isNHyperideal_iff_nmulBin`,
  `NaryHyper.NaryHyperideal.IsNHyperideal.le_radical_bot`
- `NaryHyper.NaryHyperideal.isDeltaPrimary_iff`,
  `NaryHyper.NaryHyperideal.isDeltaPrimary_iff_nmulBin`,
  `NaryHyper.NaryHyperideal.IsDeltaPrimary.nmulBin_mem`,
  `NaryHyper.NaryHyperideal.isDeltaPrimary_id_iff_isPrime`,
  `NaryHyper.NaryHyperideal.isDeltaPrimary_rad_iff_isPrimary`,
  `NaryHyper.NaryHyperideal.isDeltaPrimary_top_iff`,
  `NaryHyper.NaryHyperideal.IsDeltaPrimary.mono_expansion`,
  `NaryHyper.NaryHyperideal.IsPrime.isDeltaPrimary`
- `DiscreteHyper.idealOrderIso_radical`, `DiscreteHyper.idealOrderIso_isPrimary_iff`,
  `NaryHyper.exists_isPrimary_not_isPrime`, `NaryHyper.exists_isNHyperideal_not_isPrime`,
  `NaryHyper.exists_multivalued_isDeltaPrimary_rad_not_id`

## References

- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  ISBN `9780201003611`.
- R. Ameri and M. Norouzi, *Prime and primary hyperideals in Krasner $(m, n)$-hyperrings*,
  European J. Combin. **34** (2013), no. 2, 379–390, `doi:10.1016/j.ejc.2012.08.002`.
- A. Jaber, *Properties of $\phi$-$\delta$-primary and $2$-absorbing $\delta$-primary ideals of
  commutative rings*, Asian-Eur. J. Math. **13** (2020), no. 1, 2050026,
  `doi:10.1142/s1793557120500266`.
- H. Bordbar and I. Cristea, *Height of prime hyperideals in Krasner hyperrings*, Filomat (2017),
  `doi:10.2298/fil1719153b`.
* Mahdi Anbarloei, *Merging N-hyperideals and J-hyperideals in one frame*, arXiv:2405.01294
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NaryHyper

/-! ### Section 1: Radical Hyperideal (`NaryHyperideal.radical`) -/

namespace NaryHyperideal

section Radical
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- The radical `rad(A)` of a hyperideal `A`: intersection of all `n`-ary prime hyperideals
containing `A` (equal to `⊤` when no prime hyperideal contains `A`). -/
@[expose] def radical (A : NaryHyperideal G m n) : NaryHyperideal G m n :=
  sInf {P : NaryHyperideal G m n | A ≤ P ∧ P.IsPrime}

/-- Definitional unfolding of `NaryHyperideal.radical`. -/
lemma radical_def (A : NaryHyperideal G m n) :
    A.radical = sInf {P : NaryHyperideal G m n | A ≤ P ∧ P.IsPrime} := rfl

/-- Membership characterization for `NaryHyperideal.radical` as prime intersection. -/
theorem mem_radical_iff_prime {A : NaryHyperideal G m n} {x : G} :
    x ∈ A.radical ↔ ∀ P : NaryHyperideal G m n, A ≤ P → P.IsPrime → x ∈ P := by
  rw [radical_def, mem_sInf]
  simp only [Set.mem_ofPred_eq, and_imp]

private lemma mem_of_nmulPow_mem_of_isPrime {P : NaryHyperideal G m n} (hP : P.IsPrime) {x : G} :
    ∀ {r : ℕ}, CommKrasnerMnHyperring.nmulPow (n := n) x r ∈ P → x ∈ P
  | 0, h => by
    rw [CommKrasnerMnHyperring.nmulPow_zero] at h
    exact absurd (eq_top_iff_one_mem.mpr h) hP.ne_top
  | r + 1, h => by
    rw [CommKrasnerMnHyperring.nmulPow_succ] at h
    rcases hP.mem_or_mem h with hr | hx
    · exact mem_of_nmulPow_mem_of_isPrime hP hr
    · exact hx

/-- Krull-Zorn power characterization of the radical: `x ∈ A.radical ↔ ∃ r, nmulPow x r ∈ A`. -/
theorem mem_radical_iff_exists_nmulPow {A : NaryHyperideal G m n} {x : G} :
    x ∈ A.radical ↔ ∃ r : ℕ, CommKrasnerMnHyperring.nmulPow (n := n) x r ∈ A := by
  constructor
  · intro hx
    by_contra hnot
    push Not at hnot
    let S : Set (NaryHyperideal G m n) :=
      {B | A ≤ B ∧ ∀ r : ℕ, CommKrasnerMnHyperring.nmulPow (n := n) x r ∉ B}
    have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ B ∈ C, B ≤ ub := by
      intro C hCS hC y hy
      have hne : C.Nonempty := ⟨y, hy⟩
      refine ⟨sSup C, ⟨(hCS hy).1.trans (le_sSup hy), fun r hr ↦ ?_⟩, fun B hBC ↦ le_sSup hBC⟩
      rw [mem_sSup_of_directedOn hne hC.directedOn] at hr
      rcases hr with ⟨B, hBC, hrB⟩
      exact (hCS hBC).2 r hrB
    obtain ⟨P, hAP, ⟨_, hPpow⟩, hmax⟩ := zorn_le_nonempty₀ S hchain A ⟨le_rfl, hnot⟩
    have hP_prime : P.IsPrime := by
      rw [isPrime_iff_nmulBin]
      refine ⟨ne_top_iff_one_notMem.mpr (by simpa using hPpow 0), fun a b hab ↦ ?_⟩
      by_contra hnotab
      push Not at hnotab
      rcases hnotab with ⟨haP, hbP⟩
      have hex : ∀ c : G, c ∉ P →
          ∃ r : ℕ, CommKrasnerMnHyperring.nmulPow (n := n) x r ∈ P ⊔ spanSingleton c := by
        intro c hcP
        by_contra hnotc
        push Not at hnotc
        have hmemS : P ⊔ spanSingleton c ∈ S := ⟨hAP.trans le_sup_left, hnotc⟩
        have hle := hmax hmemS le_sup_left
        exact hcP (hle (le_sup_right (a := P) (mem_spanSingleton_self c)))
      obtain ⟨r₁, hr₁⟩ := hex a haP
      obtain ⟨r₂, hr₂⟩ := hex b hbP
      rw [mem_sup_iff] at hr₁ hr₂
      rcases hr₁ with ⟨p₁, hp₁, _, ⟨u₁, rfl⟩, hxr₁⟩
      rcases hr₂ with ⟨p₂, hp₂, _, ⟨u₂, rfl⟩, hxr₂⟩
      have hstep1 : CommKrasnerMnHyperring.nmulBin (n := n)
            (CommKrasnerMnHyperring.nmulPow (n := n) x r₁)
            (CommKrasnerMnHyperring.nmulPow (n := n) x r₂) ∈
          NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0
            (CommKrasnerMnHyperring.nmulBin (n := n) p₁
              (CommKrasnerMnHyperring.nmulPow (n := n) x r₂))
            (CommKrasnerMnHyperring.nmulBin (n := n)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
              (CommKrasnerMnHyperring.nmulPow (n := n) x r₂))) := by
        have h := Set.mem_image_of_mem
          (CommKrasnerMnHyperring.nmulBin (n := n) ·
            (CommKrasnerMnHyperring.nmulPow (n := n) x r₂)) hxr₁
        rw [CommKrasnerMnHyperring.haddN_nmulBin] at h
        have hpad : (fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n)
              (NaryHyper.pairPad (n := m) 0 p₁ (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a) j)
              (CommKrasnerMnHyperring.nmulPow (n := n) x r₂)) =
            NaryHyper.pairPad (n := m) 0
              (CommKrasnerMnHyperring.nmulBin (n := n) p₁
                (CommKrasnerMnHyperring.nmulPow (n := n) x r₂))
              (CommKrasnerMnHyperring.nmulBin (n := n)
                (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
                (CommKrasnerMnHyperring.nmulPow (n := n) x r₂)) := by
          ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
        rwa [hpad] at h
      have hstep2 : CommKrasnerMnHyperring.nmulBin (n := n)
            (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
            (CommKrasnerMnHyperring.nmulPow (n := n) x r₂) ∈
          NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0
            (CommKrasnerMnHyperring.nmulBin (n := n)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a) p₂)
            (CommKrasnerMnHyperring.nmulBin (n := n)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₂ b))) := by
        have h := Set.mem_image_of_mem
          (CommKrasnerMnHyperring.nmulBin (n := n)
            (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)) hxr₂
        rw [CommKrasnerMnHyperring.nmulBin_haddN] at h
        have hpad : (fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
              (NaryHyper.pairPad (n := m) 0 p₂ (CommKrasnerMnHyperring.nmulBin (n := n) u₂ b) j)) =
            NaryHyper.pairPad (n := m) 0
              (CommKrasnerMnHyperring.nmulBin (n := n)
                (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a) p₂)
              (CommKrasnerMnHyperring.nmulBin (n := n)
                (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
                (CommKrasnerMnHyperring.nmulBin (n := n) u₂ b)) := by
          ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
        rwa [hpad] at h
      have hprod_ab : CommKrasnerMnHyperring.nmulBin (n := n)
            (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
            (CommKrasnerMnHyperring.nmulBin (n := n) u₂ b) ∈ P := by
        have heq : CommKrasnerMnHyperring.nmulBin (n := n)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₂ b) =
            CommKrasnerMnHyperring.nmulBin (n := n)
              (CommKrasnerMnHyperring.nmulBin (n := n) u₁ u₂)
              (CommKrasnerMnHyperring.nmulBin (n := n) a b) := by
          simp only [CommKrasnerMnHyperring.nmulBin_assoc]
          congr 1
          rw [← CommKrasnerMnHyperring.nmulBin_assoc a u₂ b,
            CommKrasnerMnHyperring.nmulBin_comm a u₂, CommKrasnerMnHyperring.nmulBin_assoc]
        rw [heq]
        exact nmulBin_mem_right _ hab
      have hterm2 : CommKrasnerMnHyperring.nmulBin (n := n)
            (CommKrasnerMnHyperring.nmulBin (n := n) u₁ a)
            (CommKrasnerMnHyperring.nmulPow (n := n) x r₂) ∈ P :=
        P.haddN_pairPad_mem (nmulBin_mem_right _ hp₂) hprod_ab hstep2
      have hsum : CommKrasnerMnHyperring.nmulPow (n := n) x (r₁ + r₂) ∈ P := by
        rw [CommKrasnerMnHyperring.nmulPow_add]
        exact P.haddN_pairPad_mem (nmulBin_mem_left hp₁ _) hterm2 hstep1
      exact hPpow (r₁ + r₂) hsum
    exact hPpow 1 (by
      rw [CommKrasnerMnHyperring.nmulPow_one]
      exact mem_radical_iff_prime.mp hx P hAP hP_prime)
  · rintro ⟨r, hr⟩
    rw [mem_radical_iff_prime]
    intro P hAP hP
    exact mem_of_nmulPow_mem_of_isPrime hP (hAP hr)

/-- Positive-exponent characterization of `NaryHyperideal.radical`:
`x ∈ A.radical ↔ ∃ r : ℕ, 1 ≤ r ∧ nmulPow x r ∈ A`. -/
theorem mem_radical_iff_exists_nmulPow_pos {A : NaryHyperideal G m n} {x : G} :
    x ∈ A.radical ↔ ∃ r : ℕ, 1 ≤ r ∧ CommKrasnerMnHyperring.nmulPow (n := n) x r ∈ A := by
  rw [mem_radical_iff_exists_nmulPow]
  constructor
  · rintro ⟨_ | r, hr⟩
    · rw [CommKrasnerMnHyperring.nmulPow_zero] at hr
      rw [eq_top_iff_one_mem.mpr hr]
      exact ⟨1, le_rfl, mem_top _⟩
    · exact ⟨r + 1, Nat.succ_pos r, hr⟩
  · rintro ⟨r, _, hr⟩; exact ⟨r, hr⟩

/-- Iterated `n`-ary product characterization of `NaryHyperideal.radical`. -/
theorem mem_radical_iff_exists_iterNmul {A : NaryHyperideal G m n} {x : G} :
    x ∈ A.radical ↔
      ∃ l : ℕ, CommKrasnerMnHyperring.iterNmul (n := n) l (fun _ ↦ x) ∈ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  rw [mem_radical_iff_exists_nmulPow_pos]
  constructor
  · rintro ⟨r, _hr1, hr⟩
    refine ⟨r, ?_⟩
    rw [← CommKrasnerMnHyperring.nmulPow_eq_iterNmul]
    have hle : r ≤ r * (n - 1) + 1 := by
      have h1 : r * 1 ≤ r * (n - 1) := Nat.mul_le_mul_left r (by omega)
      omega
    have hadd : CommKrasnerMnHyperring.nmulPow (n := n) x (r * (n - 1) + 1) =
        CommKrasnerMnHyperring.nmulBin (n := n)
          (CommKrasnerMnHyperring.nmulPow (n := n) x r)
          (CommKrasnerMnHyperring.nmulPow (n := n) x (r * (n - 1) + 1 - r)) := by
      rw [← CommKrasnerMnHyperring.nmulPow_add, Nat.add_sub_cancel' hle]
    rw [hadd]
    exact nmulBin_mem_left hr _
  · rintro ⟨l, hl⟩
    refine ⟨l * (n - 1) + 1, Nat.le_add_left 1 _, ?_⟩
    rwa [CommKrasnerMnHyperring.nmulPow_eq_iterNmul]

/-- Two-branch `n`-ary characterization of `NaryHyperideal.radical`: either
`g(x^{(r)}, 1^{(n-r)}) ∈ A` with `1 ≤ r ≤ n` or `g_{(l)}(x^{(r)}) ∈ A` for `r = l(n - 1) + 1`. -/
theorem mem_radical_iff_nary {A : NaryHyperideal G m n} {x : G} :
    x ∈ A.radical ↔
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧
          NaryMul.nmul (fun i : Fin n ↦ if i.val < r then x else 1) ∈ A) ∨
        ∃ l : ℕ, CommKrasnerMnHyperring.iterNmul (n := n) l (fun _ ↦ x) ∈ A := by
  constructor
  · intro hx; exact Or.inr (mem_radical_iff_exists_iterNmul.mp hx)
  · rintro (⟨r, _hr1, hrn, hr⟩ | ⟨l, hl⟩)
    · rw [← CommKrasnerMnHyperring.nmulPow_eq_nmul_pad x hrn] at hr
      exact mem_radical_iff_exists_nmulPow.mpr ⟨r, hr⟩
    · exact mem_radical_iff_exists_iterNmul.mpr ⟨l, hl⟩

/-- Every hyperideal is contained in its radical. -/
theorem le_radical (A : NaryHyperideal G m n) : A ≤ A.radical := fun x hx ↦
  mem_radical_iff_exists_nmulPow.mpr ⟨1, by simpa using hx⟩

/-- Monotonicity of `NaryHyperideal.radical`. -/
theorem radical_mono {A B : NaryHyperideal G m n} (hAB : A ≤ B) : A.radical ≤ B.radical :=
  fun _ hx ↦ by
    rw [mem_radical_iff_exists_nmulPow] at hx ⊢
    rcases hx with ⟨r, hr⟩
    exact ⟨r, hAB hr⟩

/-- Idempotence of `NaryHyperideal.radical`: `(A.radical).radical = A.radical`. -/
@[simp] theorem radical_idem (A : NaryHyperideal G m n) : A.radical.radical = A.radical := by
  refine le_antisymm ?_ (le_radical _)
  intro x hx
  rw [mem_radical_iff_exists_nmulPow] at hx ⊢
  rcases hx with ⟨r, hr⟩
  rw [mem_radical_iff_exists_nmulPow] at hr
  rcases hr with ⟨s, hs⟩
  have hmul : ∀ a b : ℕ,
      CommKrasnerMnHyperring.nmulPow (n := n)
        (CommKrasnerMnHyperring.nmulPow (n := n) x a) b =
        CommKrasnerMnHyperring.nmulPow (n := n) x (a * b) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [CommKrasnerMnHyperring.nmulPow_succ, ih, Nat.mul_succ,
        CommKrasnerMnHyperring.nmulPow_add]
  exact ⟨r * s, by rwa [← hmul]⟩

/-- The radical of `⊤` is `⊤`. -/
@[simp] theorem radical_top : (⊤ : NaryHyperideal G m n).radical = ⊤ :=
  le_antisymm (le_top _) (le_radical _)

/-- `A.radical = ⊤` if and only if `A = ⊤`. -/
@[simp] theorem radical_eq_top {A : NaryHyperideal G m n} : A.radical = ⊤ ↔ A = ⊤ := by
  constructor
  · intro h
    have h1 : (1 : G) ∈ A.radical := h ▸ mem_top 1
    rw [mem_radical_iff_exists_nmulPow] at h1
    rcases h1 with ⟨r, hr⟩
    have h1pow : ∀ k : ℕ, CommKrasnerMnHyperring.nmulPow (n := n) (1 : G) k = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [CommKrasnerMnHyperring.nmulPow_succ, ih, CommKrasnerMnHyperring.one_nmulBin]
    rw [h1pow r] at hr
    exact eq_top_iff_one_mem.mpr hr
  · intro h; rw [h, radical_top]

/-- A prime hyperideal equals its own radical. -/
theorem IsPrime.radical_eq {P : NaryHyperideal G m n} (hP : P.IsPrime) : P.radical = P :=
  le_antisymm (fun _ hx ↦ mem_radical_iff_prime.mp hx P le_rfl hP) (le_radical P)

/-- The radical distributes over binary meets: `(A ⊓ B).radical = A.radical ⊓ B.radical`. -/
theorem radical_inf (A B : NaryHyperideal G m n) :
    (A ⊓ B).radical = A.radical ⊓ B.radical := by
  refine le_antisymm (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right)) ?_
  intro x hx
  rw [mem_inf, mem_radical_iff_exists_nmulPow, mem_radical_iff_exists_nmulPow] at hx
  rcases hx with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  rw [mem_radical_iff_exists_nmulPow]
  refine ⟨r + s, mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [CommKrasnerMnHyperring.nmulPow_add]
    exact nmulBin_mem_left hr _
  · rw [CommKrasnerMnHyperring.nmulPow_add]
    exact nmulBin_mem_right _ hs

end Radical
end NaryHyperideal

/-! ### Section 2: Radical Expansion (`HyperidealExpansion.rad`) -/

namespace HyperidealExpansion

/-- The radical hyperideal expansion `δ₁(A) = A.radical`. -/
@[expose] def rad (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    HyperidealExpansion G m n where
  toFun A := A.radical
  le_apply' A := A.le_radical
  mono' h := NaryHyperideal.radical_mono h

section RadAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Evaluation of `HyperidealExpansion.rad`. -/
@[simp] theorem rad_apply (A : NaryHyperideal G m n) : rad G m n A = A.radical := rfl

/-- Idempotence of the radical expansion `HyperidealExpansion.rad`. -/
@[simp] theorem rad_comp_rad : (rad G m n).comp (rad G m n) = rad G m n :=
  DFunLike.ext _ _ fun A ↦ NaryHyperideal.radical_idem A

/-- The radical expansion `HyperidealExpansion.rad` preserves binary intersections. -/
theorem isIntersectionPreserving_rad : (rad G m n).IsIntersectionPreserving :=
  fun A B ↦ NaryHyperideal.radical_inf A B

end RadAPI

section RadCompat
variable {G₁ G₂ : Type*} {m n : ℕ}
  [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n]

/-- Every `KrasnerMnHom` is compatible with the radical expansions `rad` (`δ₁γ₁`-homomorphism). -/
theorem isCompatHom_rad (ψ : KrasnerMnHom G₁ G₂ m n) :
    IsCompatHom (rad G₁ m n) (rad G₂ m n) ψ := by
  intro A₂
  ext x
  simp only [rad_apply, NaryHyperideal.mem_comap, NaryHyperideal.mem_radical_iff_exists_nmulPow,
    ← ψ.map_nmulPow]

end RadCompat
end HyperidealExpansion

/-! ### Section 3: `n`-ary Primary, `N`-Hyperideals, and `δ`-Primary Hyperideals -/

namespace NaryHyperideal

section Primary
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `A` is `n`-ary primary if whenever `nmul v ∈ A`, for every slot
`i : Fin n`, either `v i ∈ A` or the cofactor `nmul (Function.update v i 1)` lies in
`A.radical`. -/
@[expose] def IsPrimary (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧
    ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ A.radical

/-- Definitional unfolding of `NaryHyperideal.IsPrimary`. -/
lemma isPrimary_def (A : NaryHyperideal G m n) :
    A.IsPrimary = (A ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ A.radical) := rfl

/-- Properness of an `n`-ary primary hyperideal. -/
theorem IsPrimary.ne_top {A : NaryHyperideal G m n} (hA : A.IsPrimary) : A ≠ ⊤ := hA.1

private lemma nmul_update_pairPad_zero {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]
    [CommNarySemigroup G n] (x y : G) :
    NaryMul.nmul (Function.update (NaryHyper.pairPad (n := n) 1 x y)
      ⟨0, Nat.lt_of_lt_of_le (by decide) (NaryMonoidWithZero.two_le_n (G := G) (n := n))⟩ 1) =
      y := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpad : Function.update (NaryHyper.pairPad (n := n) 1 x y) i₀ 1 =
      NaryHyper.singlePad (n := n) 1 y ∘ Equiv.swap i₀ ⟨1, by omega⟩ := by
    ext k; have := k.isLt; simp only [Function.update_apply, NaryHyper.pairPad_apply,
      Function.comp_apply, NaryHyper.singlePad_apply, Equiv.swap_apply_def, Fin.ext_iff, i₀]
    split_ifs <;> simp_all
  rw [hpad, CommNarySemigroup.nmul_swap, NaryMonoidWithZero.nmul_one_pad]

/-- Binary characterization of `n`-ary primary hyperideals via `nmulBin`. -/
theorem isPrimary_iff_nmulBin {A : NaryHyperideal G m n} :
    A.IsPrimary ↔
      A ≠ ⊤ ∧
        ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A →
          x ∈ A ∨ y ∈ A.radical := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  constructor
  · rintro ⟨hA, hprim⟩
    refine ⟨hA, fun x y hxy ↦ ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_def] at hxy
    have hres := hprim _ hxy i₀
    have h0 : NaryHyper.pairPad (n := n) 1 x y i₀ = x := by simp [i₀]
    rwa [h0, nmul_update_pairPad_zero] at hres
  · rintro ⟨hA, hbin⟩
    refine ⟨hA, fun v hv i ↦ hbin (v i) _ ?_⟩
    rwa [← nmul_eq_nmulBin_update v i]

/-- Every `n`-ary prime hyperideal is `n`-ary primary. -/
theorem IsPrime.isPrimary {P : NaryHyperideal G m n} (hP : P.IsPrime) : P.IsPrimary := by
  rw [isPrimary_iff_nmulBin]
  exact ⟨hP.ne_top, fun x y hxy ↦ (hP.mem_or_mem hxy).imp (fun h ↦ h) (P.le_radical ·)⟩

private lemma nmulPow_nmulBin {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]
    [CommNarySemigroup G n] (x y : G) (r : ℕ) :
    CommKrasnerMnHyperring.nmulPow (n := n) (CommKrasnerMnHyperring.nmulBin (n := n) x y) r =
      CommKrasnerMnHyperring.nmulBin (n := n)
        (CommKrasnerMnHyperring.nmulPow (n := n) x r)
        (CommKrasnerMnHyperring.nmulPow (n := n) y r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [CommKrasnerMnHyperring.nmulPow_succ, ih, CommKrasnerMnHyperring.nmulBin_assoc]
    congr 1
    rw [← CommKrasnerMnHyperring.nmulBin_assoc (CommKrasnerMnHyperring.nmulPow (n := n) y r) x y,
      CommKrasnerMnHyperring.nmulBin_comm (CommKrasnerMnHyperring.nmulPow (n := n) y r) x,
      CommKrasnerMnHyperring.nmulBin_assoc]

/-- The radical of an `n`-ary primary hyperideal is `n`-ary prime. -/
theorem isPrime_radical_of_isPrimary {A : NaryHyperideal G m n} (hA : A.IsPrimary) :
    A.radical.IsPrime := by
  rw [isPrime_iff_nmulBin]
  refine ⟨mt radical_eq_top.mp hA.ne_top, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ A.radical
  · exact Or.inl hx
  · right
    rw [mem_radical_iff_exists_nmulPow] at hxy
    rcases hxy with ⟨r, hr⟩
    rw [nmulPow_nmulBin] at hr
    rcases (isPrimary_iff_nmulBin.mp hA).2 _ _ hr with hxr | hyr
    · exact absurd (mem_radical_iff_exists_nmulPow.mpr ⟨r, hxr⟩) hx
    · rw [← radical_idem A]
      exact mem_radical_iff_exists_nmulPow.mpr ⟨r, hyr⟩

end Primary

section NHyp
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `A` is an `n`-ary `N`-hyperideal if whenever `nmul v ∈ A` and
`v i ∉ (⊥ : NaryHyperideal G m n).radical`, the cofactor `nmul (Function.update v i 1)` lies in `A`.
-/
@[expose] def IsNHyperideal (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧
    ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∉ (⊥ : NaryHyperideal G m n).radical →
        NaryMul.nmul (Function.update v i 1) ∈ A

/-- Definitional unfolding of `NaryHyperideal.IsNHyperideal`. -/
lemma isNHyperideal_def (A : NaryHyperideal G m n) :
    A.IsNHyperideal = (A ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∉ (⊥ : NaryHyperideal G m n).radical →
        NaryMul.nmul (Function.update v i 1) ∈ A) := rfl

/-- Properness of an `n`-ary `N`-hyperideal. -/
theorem IsNHyperideal.ne_top {A : NaryHyperideal G m n} (hA : A.IsNHyperideal) : A ≠ ⊤ := hA.1

/-- Binary characterization of `n`-ary `N`-hyperideals via `nmulBin`. -/
theorem isNHyperideal_iff_nmulBin {A : NaryHyperideal G m n} :
    A.IsNHyperideal ↔
      A ≠ ⊤ ∧
        ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A →
          x ∉ (⊥ : NaryHyperideal G m n).radical → y ∈ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  constructor
  · rintro ⟨hA, hN⟩
    refine ⟨hA, fun x y hxy hx ↦ ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_def] at hxy
    have hres := hN _ hxy i₀ (by simpa [i₀] using hx)
    rwa [nmul_update_pairPad_zero] at hres
  · rintro ⟨hA, hbin⟩
    refine ⟨hA, fun v hv i hvi ↦ hbin (v i) _ ?_ hvi⟩
    rwa [← nmul_eq_nmulBin_update v i]

/-- Every `n`-ary `N`-hyperideal is contained in `(⊥ : NaryHyperideal G m n).radical`. -/
theorem IsNHyperideal.le_radical_bot {A : NaryHyperideal G m n} (hA : A.IsNHyperideal) :
    A ≤ (⊥ : NaryHyperideal G m n).radical := by
  intro a ha
  by_contra hnot
  have h1 : (1 : G) ∈ A := (isNHyperideal_iff_nmulBin.mp hA).2 a 1
    (by simpa using ha) hnot
  exact hA.ne_top (eq_top_iff_one_mem.mpr h1)

end NHyp

section DeltaPrimary
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Given a hyperideal expansion `δ`, a proper hyperideal `A` is `n`-ary `δ`-primary if whenever
`nmul v ∈ A`, for every slot `i : Fin n`, either `v i ∈ A` or
`nmul (Function.update v i 1) ∈ δ A`. -/
@[expose] def IsDeltaPrimary (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧
    ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ δ A

/-- Definitional unfolding of `NaryHyperideal.IsDeltaPrimary`. -/
lemma isDeltaPrimary_def (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    A.IsDeltaPrimary δ = (A ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ δ A) := rfl

/-- Properness of an `n`-ary `δ`-primary hyperideal. -/
theorem IsDeltaPrimary.ne_top {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    (hA : A.IsDeltaPrimary δ) : A ≠ ⊤ := hA.1

/-- Characterization of `NaryHyperideal.IsDeltaPrimary`. -/
theorem isDeltaPrimary_iff {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n} :
    A.IsDeltaPrimary δ ↔
      A ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
        ∀ i : Fin n, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ δ A :=
  Iff.rfl

/-- Binary characterization of `n`-ary `δ`-primary hyperideals via `nmulBin`. -/
theorem isDeltaPrimary_iff_nmulBin {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n} :
    A.IsDeltaPrimary δ ↔
      A ≠ ⊤ ∧
        ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A →
          x ∈ A ∨ y ∈ δ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  constructor
  · rintro ⟨hA, hdp⟩
    refine ⟨hA, fun x y hxy ↦ ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_def] at hxy
    have hres := hdp _ hxy i₀
    have h0 : NaryHyper.pairPad (n := n) 1 x y i₀ = x := by simp [i₀]
    rwa [h0, nmul_update_pairPad_zero] at hres
  · rintro ⟨hA, hbin⟩
    refine ⟨hA, fun v hv i ↦ hbin (v i) _ ?_⟩
    rwa [← nmul_eq_nmulBin_update v i]

/-- Binary `δ`-primary property for `nmulBin`. -/
theorem IsDeltaPrimary.nmulBin_mem {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    (hA : A.IsDeltaPrimary δ) {x y : G}
    (hxy : CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A) :
    x ∈ A ∨ y ∈ δ A :=
  (isDeltaPrimary_iff_nmulBin.mp hA).2 x y hxy

/-- `id`-primary hyperideals coincide with `n`-ary prime hyperideals. -/
theorem isDeltaPrimary_id_iff_isPrime {A : NaryHyperideal G m n} :
    A.IsDeltaPrimary (HyperidealExpansion.id G m n) ↔ A.IsPrime := by
  rw [isDeltaPrimary_iff_nmulBin, isPrime_iff_nmulBin]
  simp only [HyperidealExpansion.id_apply]

/-- `rad`-primary hyperideals coincide with `n`-ary primary hyperideals. -/
theorem isDeltaPrimary_rad_iff_isPrimary {A : NaryHyperideal G m n} :
    A.IsDeltaPrimary (HyperidealExpansion.rad G m n) ↔ A.IsPrimary := by
  rw [isDeltaPrimary_iff_nmulBin, isPrimary_iff_nmulBin]
  simp only [HyperidealExpansion.rad_apply]

/-- Every proper hyperideal is `top`-primary. -/
theorem isDeltaPrimary_top_iff {A : NaryHyperideal G m n} :
    A.IsDeltaPrimary (HyperidealExpansion.top G m n) ↔ A ≠ ⊤ :=
  ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, fun _ _ _ ↦ Or.inr (mem_top _)⟩⟩

/-- Monotonicity of `IsDeltaPrimary` in the expansion `δ`. -/
theorem IsDeltaPrimary.mono_expansion {δ γ : HyperidealExpansion G m n} (hδγ : δ ≤ γ)
    {A : NaryHyperideal G m n} (hA : A.IsDeltaPrimary δ) : A.IsDeltaPrimary γ :=
  ⟨hA.1, fun v hv i ↦ (hA.2 v hv i).imp (fun h ↦ h) (fun h ↦ hδγ A h)⟩

/-- Every `n`-ary prime hyperideal is `δ`-primary for every expansion `δ`. -/
theorem IsPrime.isDeltaPrimary {P : NaryHyperideal G m n} (hP : P.IsPrime)
    (δ : HyperidealExpansion G m n) : P.IsDeltaPrimary δ :=
  (isDeltaPrimary_id_iff_isPrime.mpr hP).mono_expansion (HyperidealExpansion.id_le δ)

end DeltaPrimary
end NaryHyperideal
end NaryHyper

/-! ### Section 4: Discrete Correspondence and Separating Witnesses -/

namespace DiscreteHyper
open NaryHyper
section RadicalPrimaryIso
variable (R : Type*) [CommRing R] (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]

/-- `idealOrderIso` preserves the radical of a hyperideal. -/
theorem idealOrderIso_radical (A : NaryHyperideal (DiscreteHyper R) m n) :
    idealOrderIso R m n A.radical = (idealOrderIso R m n A).radical := by
  have hpow : ∀ (r : R) (k : ℕ), ({ val := r } : DiscreteHyper R) ^ k = { val := r ^ k } := by
    intro r k
    induction k with
    | zero => rfl
    | succ k ih => simp [pow_succ, ih, ← DiscreteHyper.mk_mul]
  ext r
  simp only [mem_idealOrderIso, NaryHyperideal.mem_radical_iff_exists_nmulPow,
    Ideal.mem_radical_iff, nmulPow_eq, hpow]

/-- `idealOrderIso` preserves the `n`-ary primary property. -/
theorem idealOrderIso_isPrimary_iff {A : NaryHyperideal (DiscreteHyper R) m n} :
    A.IsPrimary ↔ (idealOrderIso R m n A).IsPrimary := by
  rw [NaryHyperideal.isPrimary_iff_nmulBin, Ideal.isPrimary_iff]
  constructor
  · rintro ⟨hA, hbin⟩
    refine ⟨fun h ↦ hA ((idealOrderIso R m n).injective (h.trans (idealOrderIso_top R m n).symm)),
      fun {x y} hxy ↦ ?_⟩
    have hxy' : CommKrasnerMnHyperring.nmulBin (n := n) (⟨x⟩ : DiscreteHyper R) ⟨y⟩ ∈ A := by
      simpa [nmulBin_eq] using hxy
    rcases hbin ⟨x⟩ ⟨y⟩ hxy' with hx | hy
    · exact Or.inl ((mem_idealOrderIso R m n).mpr hx)
    · right
      rw [← idealOrderIso_radical]
      exact (mem_idealOrderIso R m n).mpr hy
  · rintro ⟨hI, hmul⟩
    refine ⟨fun h ↦ hI (by rw [h, idealOrderIso_top]), fun ⟨x⟩ ⟨y⟩ hxy ↦ ?_⟩
    have hxy' : x * y ∈ idealOrderIso R m n A := by
      rw [mem_idealOrderIso]; simpa [nmulBin_eq, mk_mul] using hxy
    rcases hmul hxy' with hx | hy
    · exact Or.inl ((mem_idealOrderIso R m n).mp hx)
    · right
      rw [← idealOrderIso_radical] at hy
      exact (mem_idealOrderIso R m n).mp hy

end RadicalPrimaryIso
end DiscreteHyper

namespace NaryHyper
section Witnesses

/-- Nontrivial witness separating `n`-ary primary hyperideals from `n`-ary prime hyperideals: in
`DiscreteHyper ℤ`, `4ℤ` is `n`-ary primary and not prime. -/
theorem exists_isPrimary_not_isPrime (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      A.IsPrimary ∧ ¬ A.IsPrime := by
  let I₄ : Ideal ℤ := Ideal.span {(4 : ℤ)}
  let A : NaryHyperideal (DiscreteHyper ℤ) m n := (DiscreteHyper.idealOrderIso ℤ m n).symm I₄
  refine ⟨DiscreteHyper ℤ, inferInstance, A, ?_, ?_⟩
  · rw [DiscreteHyper.idealOrderIso_isPrimary_iff, OrderIso.apply_symm_apply]
    rw [Ideal.isPrimary_iff]
    refine ⟨fun h1 ↦ by
      have hmem : (1 : ℤ) ∈ I₄ := h1 ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at hmem
      omega, fun {x y} hxy ↦ ?_⟩
    rw [Ideal.mem_span_singleton] at hxy ⊢
    rcases hxy with ⟨k, hk⟩
    by_cases hx4 : (4 : ℤ) ∣ x
    · exact Or.inl hx4
    · right
      rw [Ideal.mem_radical_iff]
      refine ⟨2, ?_⟩
      rw [Ideal.mem_span_singleton]
      have hxne0 : x % 4 ≠ 0 := fun h ↦ hx4 (Int.dvd_of_emod_eq_zero h)
      have hxmod : x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      have hymod : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      have hmulmod : (x * y) % 4 = 0 := Int.emod_eq_zero_of_dvd ⟨k, hk⟩
      rw [Int.mul_emod] at hmulmod
      have hy2 : (2 : ℤ) ∣ y := by
        rcases hymod with hy | hy | hy | hy
        · exact ⟨2 * (y / 4), by omega⟩
        · exfalso; rcases hxmod with hx | hx | hx <;> (rw [hx, hy] at hmulmod; norm_num at hmulmod)
        · exact ⟨2 * (y / 4) + 1, by omega⟩
        · exfalso; rcases hxmod with hx | hx | hx <;> (rw [hx, hy] at hmulmod; norm_num at hmulmod)
      rcases hy2 with ⟨t, rfl⟩
      exact ⟨t * t, by ring⟩
  · rw [DiscreteHyper.idealOrderIso_isPrime_iff, OrderIso.apply_symm_apply, Ideal.isPrime_iff]
    rintro ⟨_, hmul⟩
    have h4 : (2 : ℤ) * 2 ∈ I₄ := Ideal.subset_span (Set.mem_singleton (4 : ℤ))
    rcases hmul h4 with h2 | h2 <;>
      · rw [Ideal.mem_span_singleton] at h2
        omega

/-- Nontrivial witness separating `n`-ary `N`-hyperideals from `n`-ary prime hyperideals: in
`DiscreteHyper (ZMod 4)`, `⊥` is an `n`-ary `N`-hyperideal that is not prime. -/
theorem exists_isNHyperideal_not_isPrime (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      A.IsNHyperideal ∧ ¬ A.IsPrime := by
  have hnt : Nontrivial (DiscreteHyper (ZMod 4)) :=
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases congrArg DiscreteHyper.val h⟩
  refine ⟨DiscreteHyper (ZMod 4), inferInstance, ⊥, ?_, ?_⟩
  · rw [NaryHyperideal.isNHyperideal_iff_nmulBin]
    refine ⟨(NaryHyperideal.bot_ne_top_iff_nontrivial).mpr hnt, fun ⟨x⟩ ⟨y⟩ hxy hx ↦ ?_⟩
    have h2rad : (⟨2⟩ : DiscreteHyper (ZMod 4)) ∈
        (⊥ : NaryHyperideal (DiscreteHyper (ZMod 4)) m n).radical := by
      rw [NaryHyperideal.mem_radical_iff_exists_nmulPow]
      refine ⟨2, ?_⟩
      rw [NaryHyperideal.mem_bot, DiscreteHyper.nmulPow_eq]
      exact DiscreteHyper.ext rfl
    have hx0 : x ≠ 0 := fun h ↦ hx (by rw [h]; exact NaryHyperideal.zero_mem _)
    have hx2 : x ≠ 2 := fun h ↦ hx (by rw [h]; exact h2rad)
    rw [NaryHyperideal.mem_bot, DiscreteHyper.nmulBin_eq] at hxy
    rw [NaryHyperideal.mem_bot]
    have hxy0 : x * y = 0 := congrArg DiscreteHyper.val hxy
    apply DiscreteHyper.ext
    change y = 0
    fin_cases x
    · exact absurd rfl hx0
    · fin_cases y <;> cases hxy0; rfl
    · exact absurd rfl hx2
    · fin_cases y <;> cases hxy0; rfl
  · rw [NaryHyperideal.isPrime_iff_nmulBin]
    rintro ⟨_, hbin⟩
    have h22 : CommKrasnerMnHyperring.nmulBin (n := n) (⟨2⟩ : DiscreteHyper (ZMod 4)) ⟨2⟩ ∈
        (⊥ : NaryHyperideal (DiscreteHyper (ZMod 4)) m n) := by
      rw [NaryHyperideal.mem_bot, DiscreteHyper.nmulBin_eq]
      exact DiscreteHyper.ext rfl
    rcases hbin ⟨2⟩ ⟨2⟩ h22 with h | h <;>
      · rw [NaryHyperideal.mem_bot] at h
        have hv : (2 : ZMod 4) = 0 := congrArg DiscreteHyper.val h
        cases hv

/-- Nontrivial genuinely multivalued witness separating `rad`-primary (`n`-ary primary)
hyperideals from `id`-primary (`n`-ary prime) hyperideals for all `m, n ≥ 2`: in the binary-lifted
sign hyperring `NatSignHyper`, `A = {x | 4 ∣ x.val}` and `a = ⟨2⟩` satisfy `A.colonElem a ≠ A`,
`A.colonElem a ≠ ⊤`, `A.IsDeltaPrimary (rad G m n)`, and `¬ A.IsDeltaPrimary (id G m n)`, while
`haddN (pairPad 0 1 1) = {⟨2⟩, 0}` is nontrivial. -/
theorem exists_multivalued_isDeltaPrimary_rad_not_id (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n) (a : G),
      (∃ v : Fin m → G, (NaryHyperAdd.haddN v).Nontrivial) ∧
        A.colonElem a ≠ A ∧ A.colonElem a ≠ ⊤ ∧
        A.IsDeltaPrimary (HyperidealExpansion.rad G m n) ∧
        ¬ A.IsDeltaPrimary (HyperidealExpansion.id G m n) := by
  let _ : CommKrasnerMnHyperring NatSignHyper m n :=
    CommKrasnerHyperring.toCommKrasnerMnHyperring NatSignHyper m n
  let A : NaryHyperideal NatSignHyper m n :=
    NaryHyperideal.ofBinary {x : NatSignHyper | 4 ∣ x.val}
      (by change 4 ∣ (0 : NatSignHyper).val; simp)
      (fun {x} hx ↦ by simpa using hx)
      (fun {x y} hx hy z hz ↦ by
        change z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y) at hz
        rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_haddN_pairPad_eq] at hz
        rcases x with ⟨u⟩; rcases y with ⟨v⟩
        rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        change 4 ∣ z.val
        rcases hz with rfl | rfl
        · exact Nat.dvd_add hx hy
        · change 4 ∣ Nat.dist u v
          rw [Nat.dist]
          exact Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx))
      (fun r {x} hx ↦ by
        change 4 ∣ (CommKrasnerMnHyperring.nmulBin (n := n) r x).val
        rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, NatSignHyper.val_mul]
        exact dvd_mul_of_dvd_right hx r.val)
  have hmemA : ∀ x : NatSignHyper, x ∈ A ↔ 4 ∣ x.val := fun _ ↦ Iff.rfl
  have hpow : ∀ (v : ℕ) (r : ℕ),
      CommKrasnerMnHyperring.nmulPow (n := n) (⟨v⟩ : NatSignHyper) r = ⟨v ^ r⟩ := by
    intro v r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [CommKrasnerMnHyperring.nmulPow_succ, ih,
        CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, ← NatSignHyper.mk_mul,
        pow_succ]
  let a : NatSignHyper := ⟨2⟩
  refine ⟨NatSignHyper, inferInstance, A, a,
    ⟨NaryHyper.pairPad (n := m) 0 1 1, by
      rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_haddN_pairPad_eq]
      exact NatSignHyper.nontrivial_hadd_one_one⟩,
    ?_, ?_, ?_, ?_⟩
  · intro heq
    have ha : a ∈ A.colonElem a := by
      rw [NaryHyperideal.mem_colonElem,
        CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, hmemA,
        NatSignHyper.val_mul]
      decide
    rw [heq, hmemA] at ha
    exact absurd ha (by decide)
  · rw [NaryHyperideal.colonElem_ne_top_iff, hmemA]
    decide
  · rw [NaryHyperideal.isDeltaPrimary_iff_nmulBin]
    refine ⟨NaryHyperideal.ne_top_iff_one_notMem.mpr
        (by rw [hmemA, NatSignHyper.val_one]; decide),
      fun ⟨u⟩ ⟨v⟩ hxy ↦ ?_⟩
    rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, hmemA,
      NatSignHyper.val_mul] at hxy
    by_cases hu : 4 ∣ u
    · exact Or.inl ((hmemA ⟨u⟩).mpr hu)
    · right
      rw [HyperidealExpansion.rad_apply, NaryHyperideal.mem_radical_iff_exists_nmulPow]
      refine ⟨2, ?_⟩
      rw [hpow v 2, hmemA]
      have _hu4 : u % 4 ≠ 0 := fun h ↦ hu (Nat.dvd_of_mod_eq_zero h)
      have humod : u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
      have hvmod : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
      have hmulmod : (u * v) % 4 = 0 := Nat.mod_eq_zero_of_dvd hxy
      rw [Nat.mul_mod] at hmulmod
      have hv2 : 2 ∣ v := by
        rcases hvmod with hv | hv | hv | hv
        · exact ⟨2 * (v / 4), by omega⟩
        · exfalso
          rcases humod with hu' | hu' | hu' <;> (rw [hu', hv] at hmulmod; norm_num at hmulmod)
        · exact ⟨2 * (v / 4) + 1, by omega⟩
        · exfalso
          rcases humod with hu' | hu' | hu' <;> (rw [hu', hv] at hmulmod; norm_num at hmulmod)
      rcases hv2 with ⟨t, rfl⟩
      exact ⟨t * t, by ring⟩
  · intro hid
    have haa : CommKrasnerMnHyperring.nmulBin (n := n) a a ∈ A := by
      rw [CommKrasnerHyperring.toCommKrasnerMnHyperring_nmulBin_eq, hmemA,
        NatSignHyper.val_mul]
      decide
    rcases hid.nmulBin_mem haa with ha | ha
    · rw [hmemA] at ha; exact absurd ha (by decide)
    · rw [HyperidealExpansion.id_apply, hmemA] at ha; exact absurd ha (by decide)

end Witnesses
end NaryHyper

end
