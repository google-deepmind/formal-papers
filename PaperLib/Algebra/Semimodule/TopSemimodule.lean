module

public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Atoms

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Top Semimodules

A semimodule $M$ over a commutative semiring $R$ is a *top semimodule* (`Module.IsTopSemimodule`)
if the family of closed prime-support sets $\{P \le M \mid P \text{ prime},\; N \le P\}$ is closed
under binary unions, i.e., for all submodules $N_1, N_2 \le M$ there exists a submodule
$N_3 \le M$ with $V(N_1) \cup V(N_2) = V(N_3)$. This module develops the defining class, its
subsingleton instance, the at-most-two bound on submodules that are simultaneously atoms and prime,
and positive and negative witnesses over $\mathbb{Z}$.

## Main declarations

- `Module.IsTopSemimodule`, `Module.isTopSemimodule_iff`,
  `Module.IsTopSemimodule.of_subsingleton`: top-semimodule typeclass, characterization, and
  subsingleton instance.
- `Module.IsTopSemimodule.atMostTwo_isAtom_isPrime`: a top semimodule has at most two distinct
  submodules that are simultaneously atoms and prime.
- `Module.isTopSemimodule_zmod_four`, `Module.not_isTopSemimodule_int_prod_int`,
  `Module.zmod_two_prod_three_isPrime_iff`, `Module.isTopSemimodule_zmod_two_prod_three`,
  `Module.not_isTopSemimodule_zmod_two_prod_two`: positive top-module witnesses
  ($\mathbb{Z}/4\mathbb{Z}$ and $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$) and
  negative witnesses ($\mathbb{Z} \times \mathbb{Z}$ and
  $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$).

## References

* Amartya Goswami, *Some classes of subsemimodule spaces*, arXiv:2303.00267 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Module

section TopSemimodule

/-- A semimodule `M` over a commutative semiring `R` is a *top semimodule* if the family of
closed prime-support subsets `{P : Submodule R M | P.IsPrime ∧ N ≤ P}` is closed under binary
unions. -/
class IsTopSemimodule (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every binary union of closed prime-support sets is again a closed prime-support set. -/
  exists_eq_union_prime :
    ∀ N₁ N₂ : Submodule R M,
      ∃ N₃ : Submodule R M,
        {P : Submodule R M | P.IsPrime ∧ N₁ ≤ P} ∪
            {P : Submodule R M | P.IsPrime ∧ N₂ ≤ P} =
          {P : Submodule R M | P.IsPrime ∧ N₃ ≤ P}

/-- Characterization of `Module.IsTopSemimodule`. -/
theorem isTopSemimodule_iff (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsTopSemimodule R M ↔
      ∀ N₁ N₂ : Submodule R M,
        ∃ N₃ : Submodule R M,
          {P : Submodule R M | P.IsPrime ∧ N₁ ≤ P} ∪
              {P : Submodule R M | P.IsPrime ∧ N₂ ≤ P} =
            {P : Submodule R M | P.IsPrime ∧ N₃ ≤ P} :=
  ⟨fun h ↦ h.exists_eq_union_prime, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton semimodule is trivially a top semimodule. -/
instance IsTopSemimodule.of_subsingleton {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Subsingleton M] : IsTopSemimodule R M where
  exists_eq_union_prime _ _ := by
    refine ⟨⊥, ?_⟩
    ext P
    simp only [Set.mem_union, Set.mem_ofPred_eq, bot_le, and_true]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hP ↦ absurd ⟨P, hP⟩ Submodule.not_exists_isPrime_of_subsingleton⟩

/-- A top semimodule can contain at most two submodules that are simultaneously atoms and
prime. -/
theorem IsTopSemimodule.atMostTwo_isAtom_isPrime {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [IsTopSemimodule R M] {P₁ P₂ P₃ : Submodule R M}
    (ha₁ : IsAtom P₁) (ha₂ : IsAtom P₂) (ha₃ : IsAtom P₃)
    (hp₁ : P₁.IsPrime) (hp₂ : P₂.IsPrime) (hp₃ : P₃.IsPrime) :
    P₁ = P₂ ∨ P₃ = P₁ ∨ P₃ = P₂ := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h₁₂, h₃₁, h₃₂⟩
  obtain ⟨N₃, hN₃⟩ := IsTopSemimodule.exists_eq_union_prime P₁ P₂
  have hmem₁ : P₁ ∈ {P : Submodule R M | P.IsPrime ∧ N₃ ≤ P} := hN₃ ▸ Or.inl ⟨hp₁, le_rfl⟩
  have hmem₂ : P₂ ∈ {P : Submodule R M | P.IsPrime ∧ N₃ ≤ P} := hN₃ ▸ Or.inr ⟨hp₂, le_rfl⟩
  have hle_bot : N₃ ≤ ⊥ := by
    rw [← ha₁.inf_eq_bot_of_ne ha₂ h₁₂]
    exact le_inf hmem₁.2 hmem₂.2
  have hmem₃ : P₃ ∈ {P : Submodule R M | P.IsPrime ∧ N₃ ≤ P} := ⟨hp₃, hle_bot.trans bot_le⟩
  rw [← hN₃] at hmem₃
  rcases hmem₃ with ⟨_, h₁₃⟩ | ⟨_, h₂₃⟩
  · exact h₃₁ ((ha₃.le_iff_eq ha₁.ne_bot).mp h₁₃).symm
  · exact h₃₂ ((ha₃.le_iff_eq ha₂.ne_bot).mp h₂₃).symm

end TopSemimodule

section TopSemimoduleWitnesses

private lemma zmod_eq_val_zsmul_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (x.val : ℤ) • (1 : ZMod n) = x := by
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_prime_bot_isPrime (p : ℕ) [Fact p.Prime] :
    (⊥ : Submodule ℤ (ZMod p)).IsPrime := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne : (0 : ZMod p) ≠ 1 := fun h ↦ by
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
      ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mp (by simpa using h.symm))
    have hlt := hp.one_lt
    omega
  refine ⟨fun htop ↦ hne ((Submodule.mem_bot ℤ).mp (htop ▸ Submodule.mem_top :
      (1 : ZMod p) ∈ ⊥)).symm, fun {r x} hrx ↦ ?_⟩
  rw [Submodule.mem_bot, zsmul_eq_mul] at hrx
  have hxval : (x.val : ℤ) • (1 : ZMod p) = x := zmod_eq_val_zsmul_one x
  have hdvd : (p : ℤ) ∣ r * (x.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [zsmul_eq_mul, hxval] using hrx
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp hdvd with hr | hx
  · exact Or.inr (Submodule.mem_colon_univ_iff.mpr fun y ↦ by
      rw [Submodule.mem_bot, zsmul_eq_mul,
        (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hr, zero_mul])
  · refine Or.inl ((Submodule.mem_bot ℤ).mpr ?_)
    have hx0 : ((x.val : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
    rw [← hxval, zsmul_eq_mul, hx0, zero_mul]

private lemma zmod_four_prime_eq (P : Submodule ℤ (ZMod 4)) (hP : P.IsPrime) :
    P = Submodule.span ℤ {(2 : ZMod 4)} := by
  have hnot1 : (1 : ZMod 4) ∉ P := fun h1 ↦
    hP.ne_top (Submodule.eq_top_iff'.mpr fun x ↦
      zmod_eq_val_zsmul_one x ▸ P.smul_mem (x.val : ℤ) h1)
  have h4col : (4 : ℤ) ∈ P.colon Set.univ := Submodule.mem_colon_univ_iff.mpr fun x ↦
    (by fin_cases x <;> decide : (4 : ℤ) • x = 0) ▸ P.zero_mem
  have h2col : (2 : ℤ) ∈ P.colon Set.univ :=
    (hP.isPrime_colon_univ.mem_or_mem
      (show ((2 : ℤ) * 2) ∈ P.colon Set.univ from h4col)).elim id id
  have h2mem : (2 : ZMod 4) ∈ P :=
    (by decide : (2 : ℤ) • (1 : ZMod 4) = 2) ▸ Submodule.mem_colon_univ_iff.mp h2col 1
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h2mem))
  intro x hx
  fin_cases x <;> first
    | exact Submodule.zero_mem _
    | exact absurd hx hnot1
    | exact Submodule.mem_span_singleton_self (2 : ZMod 4)
    | exact absurd ((by decide : (3 : ℤ) • (3 : ZMod 4) = 1) ▸ P.smul_mem (3 : ℤ) hx) hnot1

/-- Positive top-module witness: `ZMod 4` over `ℤ` is a top module (whose unique prime
submodule is `Submodule.span ℤ {(2 : ZMod 4)}`). -/
theorem isTopSemimodule_zmod_four : IsTopSemimodule ℤ (ZMod 4) where
  exists_eq_union_prime N₁ N₂ := by
    let P₀ : Submodule ℤ (ZMod 4) := Submodule.span ℤ {(2 : ZMod 4)}
    by_cases h : N₁ ≤ P₀ ∨ N₂ ≤ P₀
    · refine ⟨P₀, ?_⟩
      ext P
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun hU ↦ hU.elim (fun ⟨hP, _⟩ ↦ ⟨hP, (zmod_four_prime_eq P hP).ge⟩)
          (fun ⟨hP, _⟩ ↦ ⟨hP, (zmod_four_prime_eq P hP).ge⟩),
        fun ⟨hP, _⟩ ↦ ?_⟩
      have hEq : P = P₀ := zmod_four_prime_eq P hP
      exact h.elim (fun h₁ ↦ Or.inl ⟨hP, hEq ▸ h₁⟩) (fun h₂ ↦ Or.inr ⟨hP, hEq ▸ h₂⟩)
    · push Not at h
      refine ⟨⊤, ?_⟩
      ext P
      simp only [Set.mem_union, Set.mem_ofPred_eq, top_le_iff]
      refine ⟨fun hU ↦ hU.elim
          (fun ⟨hP, hNP⟩ ↦ absurd (hNP.trans (zmod_four_prime_eq P hP).le) h.1)
          (fun ⟨hP, hNP⟩ ↦ absurd (hNP.trans (zmod_four_prime_eq P hP).le) h.2), ?_⟩
      rintro ⟨hP, rfl⟩
      exact absurd hP Submodule.not_isPrime_top

/-- Negative top-module witness: `ℤ × ℤ` over `ℤ` is not a top module. -/
theorem not_isTopSemimodule_int_prod_int : ¬ IsTopSemimodule ℤ (ℤ × ℤ) := by
  intro htop
  let P₂ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
  have hI₂ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hP₂ : P₂.IsPrime := Submodule.isPrime_iff_idealIsPrime.mpr hI₂
  let N₁ : Submodule ℤ (ℤ × ℤ) := P₂.prod ⊤
  let N₂ : Submodule ℤ (ℤ × ℤ) := (⊤ : Submodule ℤ ℤ).prod P₂
  let Q : Submodule ℤ (ℤ × ℤ) := P₂.prod P₂
  have hN₁ : N₁.IsPrime := Submodule.isPrime_prod_left_top_iff.mpr hP₂
  have hN₂ : N₂.IsPrime := Submodule.isPrime_prod_top_right_iff.mpr hP₂
  have hQ : Q.IsPrime := Submodule.isPrime_prod_self_iff.mpr hI₂
  obtain ⟨N₃, hN₃⟩ := htop.exists_eq_union_prime N₁ N₂
  have hinf : N₁ ⊓ N₂ = Q := by ext ⟨a, b⟩; simp [N₁, N₂, Q]
  have hmemQ := (Set.ext_iff.mp hN₃ Q).mpr ⟨hQ,
    hinf ▸ le_inf ((Set.ext_iff.mp hN₃ N₁).mp (Or.inl ⟨hN₁, le_rfl⟩)).2
      ((Set.ext_iff.mp hN₃ N₂).mp (Or.inr ⟨hN₂, le_rfl⟩)).2⟩
  rcases hmemQ with ⟨_, h₁Q⟩ | ⟨_, h₂Q⟩
  · exact absurd (Ideal.mem_span_singleton.mp
      (h₁Q (show ((0 : ℤ), (1 : ℤ)) ∈ N₁ from ⟨Submodule.zero_mem P₂, trivial⟩)).2)
      (by decide)
  · exact absurd (Ideal.mem_span_singleton.mp
      (h₂Q (show ((1 : ℤ), (0 : ℤ)) ∈ N₂ from ⟨trivial, Submodule.zero_mem P₂⟩)).1)
      (by decide)

private lemma zmod_two_prod_three_cases (N : Submodule ℤ (ZMod 2 × ZMod 3)) :
    N = ⊥ ∨ N = (⊥ : Submodule ℤ (ZMod 2)).prod (⊤ : Submodule ℤ (ZMod 3)) ∨
      N = (⊤ : Submodule ℤ (ZMod 2)).prod (⊥ : Submodule ℤ (ZMod 3)) ∨ N = ⊤ := by
  have hgen₁ : ∀ a : ZMod 2, ∀ b : ZMod 3, (a, b) ∈ N → a = 1 →
      ((1 : ZMod 2), (0 : ZMod 3)) ∈ N := fun a b hab ha ↦ by
    subst ha
    exact (by decide : ∀ y : ZMod 3, (3 : ℤ) • ((1 : ZMod 2), y) = (1, 0)) b ▸
      N.smul_mem 3 hab
  have hgen₂ : ∀ a : ZMod 2, ∀ b : ZMod 3, (a, b) ∈ N → b ≠ 0 →
      ((0 : ZMod 2), (1 : ZMod 3)) ∈ N := fun a b hab hb ↦ by
    have h0b : ((0 : ZMod 2), b) ∈ N :=
      (by decide : ∀ x : ZMod 2, ∀ y : ZMod 3, (4 : ℤ) • (x, y) = (0, y)) a b ▸
        N.smul_mem 4 hab
    fin_cases b <;> first
      | exact absurd rfl hb
      | exact h0b
      | exact (by decide : (2 : ℤ) • ((0 : ZMod 2), (2 : ZMod 3)) = (0, 1)) ▸
          N.smul_mem 2 h0b
  by_cases h10 : ((1 : ZMod 2), (0 : ZMod 3)) ∈ N <;>
    by_cases h01 : ((0 : ZMod 2), (1 : ZMod 3)) ∈ N
  · right; right; right
    refine Submodule.eq_top_iff'.mpr fun ⟨a, b⟩ ↦ ?_
    have ha : (a, (0 : ZMod 3)) ∈ N := by
      fin_cases a <;> first | exact N.zero_mem | exact h10
    have hb : ((0 : ZMod 2), b) ∈ N := by
      fin_cases b <;> first
        | exact N.zero_mem
        | exact h01
        | exact (by decide : (2 : ℤ) • ((0 : ZMod 2), (1 : ZMod 3)) = (0, 2)) ▸
            N.smul_mem 2 h01
    exact (by simp : (a, b) = (a, 0) + (0, b)) ▸ N.add_mem ha hb
  · right; right; left
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab
      refine ⟨trivial, (Submodule.mem_bot ℤ).mpr ?_⟩
      by_contra hb0
      exact h01 (hgen₂ a b hab hb0)
    · rintro ⟨a, b⟩ ⟨_, hb⟩
      dsimp at hb
      rw [(Submodule.mem_bot ℤ).mp hb]
      fin_cases a <;> first | exact N.zero_mem | exact h10
  · right; left
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab
      refine ⟨(Submodule.mem_bot ℤ).mpr ?_, trivial⟩
      by_contra ha0
      exact h10 (hgen₁ a b hab (by fin_cases a <;> first | exact absurd rfl ha0 | rfl))
    · rintro ⟨a, b⟩ ⟨ha, _⟩
      dsimp at ha
      rw [(Submodule.mem_bot ℤ).mp ha]
      fin_cases b <;> first
        | exact N.zero_mem
        | exact h01
        | exact (by decide : (2 : ℤ) • ((0 : ZMod 2), (1 : ZMod 3)) = (0, 2)) ▸
            N.smul_mem 2 h01
  · left
    refine eq_bot_iff.mpr fun ⟨a, b⟩ hab ↦ ?_
    have ha0 : a = 0 := by
      by_contra h
      exact h10 (hgen₁ a b hab (by fin_cases a <;> first | exact absurd rfl h | rfl))
    have hb0 : b = 0 := by
      by_contra h
      exact h01 (hgen₂ a b hab h)
    exact (Submodule.mem_bot ℤ).mpr (Prod.ext ha0 hb0)

/-- A `ℤ`-submodule of `ZMod 2 × ZMod 3` is prime if and only if it equals
`(⊥ : Submodule ℤ (ZMod 2)).prod ⊤` or `(⊤ : Submodule ℤ (ZMod 2)).prod ⊥`. -/
theorem zmod_two_prod_three_isPrime_iff (P : Submodule ℤ (ZMod 2 × ZMod 3)) :
    P.IsPrime ↔
      P = (⊥ : Submodule ℤ (ZMod 2)).prod (⊤ : Submodule ℤ (ZMod 3)) ∨
        P = (⊤ : Submodule ℤ (ZMod 2)).prod (⊥ : Submodule ℤ (ZMod 3)) := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun hP ↦ ?_, ?_⟩
  · rcases zmod_two_prod_three_cases P with rfl | rfl | rfl | rfl
    · exfalso
      rcases hP.mem_or_mem ((Submodule.mem_bot ℤ).mpr (by decide) :
          (2 : ℤ) • ((1 : ZMod 2), (0 : ZMod 3)) ∈ (⊥ : Submodule ℤ (ZMod 2 × ZMod 3))) with
        hx | hr
      · exact absurd ((Submodule.mem_bot ℤ).mp hx) (by decide)
      · exact absurd ((Submodule.mem_bot ℤ).mp (Submodule.mem_colon_univ_iff.mp hr (0, 1)))
          (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hP Submodule.not_isPrime_top
  · rintro (rfl | rfl)
    · exact Submodule.isPrime_prod_left_top_iff.mpr (zmod_prime_bot_isPrime 2)
    · exact Submodule.isPrime_prod_top_right_iff.mpr (zmod_prime_bot_isPrime 3)

/-- Positive top-module witness: `ZMod 2 × ZMod 3` over `ℤ` is a top module (with two distinct
prime submodules `⊥ × ⊤` and `⊤ × ⊥`). -/
theorem isTopSemimodule_zmod_two_prod_three : IsTopSemimodule ℤ (ZMod 2 × ZMod 3) where
  exists_eq_union_prime N₁ N₂ := by
    refine ⟨N₁ ⊓ N₂, ?_⟩
    ext P
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim (fun ⟨hP, h₁⟩ ↦ ⟨hP, inf_le_left.trans h₁⟩)
      (fun ⟨hP, h₂⟩ ↦ ⟨hP, inf_le_right.trans h₂⟩), fun ⟨hP, hinf⟩ ↦ ?_⟩
    let P₁ : Submodule ℤ (ZMod 2 × ZMod 3) := (⊥ : Submodule ℤ (ZMod 2)).prod ⊤
    let P₂ : Submodule ℤ (ZMod 2 × ZMod 3) := (⊤ : Submodule ℤ (ZMod 2)).prod ⊥
    have not_le_P₁ : ∀ N : Submodule ℤ (ZMod 2 × ZMod 3), ¬ N ≤ P₁ →
        ((1 : ZMod 2), (0 : ZMod 3)) ∈ N := fun N hN ↦ by
      rcases zmod_two_prod_three_cases N with rfl | rfl | rfl | rfl <;> first
        | exact absurd bot_le hN
        | exact absurd le_rfl hN
        | exact ⟨trivial, (Submodule.mem_bot ℤ).mpr rfl⟩
        | exact trivial
    have not_le_P₂ : ∀ N : Submodule ℤ (ZMod 2 × ZMod 3), ¬ N ≤ P₂ →
        ((0 : ZMod 2), (1 : ZMod 3)) ∈ N := fun N hN ↦ by
      rcases zmod_two_prod_three_cases N with rfl | rfl | rfl | rfl <;> first
        | exact absurd bot_le hN
        | exact ⟨(Submodule.mem_bot ℤ).mpr rfl, trivial⟩
        | exact absurd le_rfl hN
        | exact trivial
    rcases (zmod_two_prod_three_isPrime_iff P).mp hP with rfl | rfl
    · by_cases h₁ : N₁ ≤ P₁
      · exact Or.inl ⟨hP, h₁⟩
      · by_cases h₂ : N₂ ≤ P₁
        · exact Or.inr ⟨hP, h₂⟩
        · exact absurd ((Submodule.mem_bot ℤ).mp
            (hinf ⟨not_le_P₁ N₁ h₁, not_le_P₁ N₂ h₂⟩).1) (by decide)
    · by_cases h₁ : N₁ ≤ P₂
      · exact Or.inl ⟨hP, h₁⟩
      · by_cases h₂ : N₂ ≤ P₂
        · exact Or.inr ⟨hP, h₂⟩
        · exact absurd ((Submodule.mem_bot ℤ).mp
            (hinf ⟨not_le_P₂ N₁ h₁, not_le_P₂ N₂ h₂⟩).2) (by decide)

private lemma zmod_two_sq_isAtom_of_mem_only {P : Submodule ℤ (ZMod 2 × ZMod 2)}
    {v : ZMod 2 × ZMod 2} (hv0 : v ≠ 0) (hvP : v ∈ P)
    (huniq : ∀ x ∈ P, x = 0 ∨ x = v) : IsAtom P := by
  refine ⟨fun hbot ↦ hv0 ((Submodule.mem_bot ℤ).mp (hbot ▸ hvP)), fun K hK ↦ ?_⟩
  by_contra hbot
  obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  rcases huniq y (hK.le hyK) with rfl | rfl
  · exact hy0 rfl
  · exact hK.ne (le_antisymm hK.le fun x hx ↦
      (huniq x hx).elim (fun h ↦ h ▸ K.zero_mem) (fun h ↦ h ▸ hyK))

/-- Negative top-module witness: `ZMod 2 × ZMod 2` over `ℤ` is not a top module, as it
contains three distinct prime atoms (`⊥ × ⊤`, `⊤ × ⊥`, and `ker (fst + snd)`). -/
theorem not_isTopSemimodule_zmod_two_prod_two : ¬ IsTopSemimodule ℤ (ZMod 2 × ZMod 2) := by
  intro htop
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₁ : Submodule ℤ (ZMod 2 × ZMod 2) := (⊥ : Submodule ℤ (ZMod 2)).prod ⊤
  let P₂ : Submodule ℤ (ZMod 2 × ZMod 2) := (⊤ : Submodule ℤ (ZMod 2)).prod ⊥
  let ψ : ZMod 2 × ZMod 2 →ₗ[ℤ] ZMod 2 := LinearMap.fst ℤ _ _ + LinearMap.snd ℤ _ _
  let P₃ : Submodule ℤ (ZMod 2 × ZMod 2) := LinearMap.ker ψ
  have ha₁ : IsAtom P₁ := zmod_two_sq_isAtom_of_mem_only (v := (0, 1)) (by decide) ⟨rfl, trivial⟩
    fun ⟨a, b⟩ ⟨ha, _⟩ ↦ by
      dsimp at ha
      rw [(Submodule.mem_bot ℤ).mp ha]
      fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  have ha₂ : IsAtom P₂ := zmod_two_sq_isAtom_of_mem_only (v := (1, 0)) (by decide) ⟨trivial, rfl⟩
    fun ⟨a, b⟩ ⟨_, hb⟩ ↦ by
      dsimp at hb
      rw [(Submodule.mem_bot ℤ).mp hb]
      fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have ha₃ : IsAtom P₃ := zmod_two_sq_isAtom_of_mem_only (v := (1, 1)) (by decide)
    (LinearMap.mem_ker.mpr (by decide)) fun ⟨a, b⟩ hx ↦ by
      have hsum : a + b = 0 := LinearMap.mem_ker.mp hx
      fin_cases a <;> fin_cases b <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hsum (by decide)
  have hp₁ : P₁.IsPrime :=
    Submodule.isPrime_prod_left_top_iff.mpr (zmod_prime_bot_isPrime 2)
  have hp₂ : P₂.IsPrime :=
    Submodule.isPrime_prod_top_right_iff.mpr (zmod_prime_bot_isPrime 2)
  have hp₃ : P₃.IsPrime := by
    change ((⊥ : Submodule ℤ (ZMod 2)).comap ψ).IsPrime
    rw [Submodule.isPrime_comap_iff_of_surjective fun y ↦ ⟨(y, 0), add_zero y⟩]
    exact zmod_prime_bot_isPrime 2
  rcases IsTopSemimodule.atMostTwo_isAtom_isPrime ha₁ ha₂ ha₃ hp₁ hp₂ hp₃ with h | h | h
  · have hm : ((0 : ZMod 2), (1 : ZMod 2)) ∈ P₂ :=
      h ▸ (⟨(Submodule.mem_bot ℤ).mpr rfl, trivial⟩ : ((0 : ZMod 2), (1 : ZMod 2)) ∈ P₁)
    exact absurd ((Submodule.mem_bot ℤ).mp hm.2) (by decide)
  · have hm : ((1 : ZMod 2), (1 : ZMod 2)) ∈ P₁ :=
      h ▸ (LinearMap.mem_ker.mpr (by decide) : ((1 : ZMod 2), (1 : ZMod 2)) ∈ P₃)
    exact absurd ((Submodule.mem_bot ℤ).mp hm.1) (by decide)
  · have hm : ((1 : ZMod 2), (1 : ZMod 2)) ∈ P₂ :=
      h ▸ (LinearMap.mem_ker.mpr (by decide) : ((1 : ZMod 2), (1 : ZMod 2)) ∈ P₃)
    exact absurd ((Submodule.mem_bot ℤ).mp hm.2) (by decide)

end TopSemimoduleWitnesses

end Module
