module

public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Choice-Free Cardinal Subtraction, Swallowing, and Finite Division

This module develops Tarski--Lindenbaum cardinal subtraction and swallowing calculus together with
the Lindenbaum--Tarski choice-free finite division laws (Lindenbaum--Tarski 1926; Tarski 1949) for
cardinal embeddings and equivalences:

1. **Cardinal swallowing (`Set.Swallows`)**: $A \ll B$ holds when $A \oplus B \hookrightarrow B$,
   equivalently $A \oplus B \simeq B$, and equivalently (via Hilbert's Hotel)
   $A \times \mathbb{N} \hookrightarrow B$. Finite and $\mathrm{Fin}$-indexed sums of swallowed sets
   remain swallowed.
2. **Tarski--Lindenbaum subtraction and pre-swallowing laws**:
   - $A \oplus C \hookrightarrow B \oplus C \implies \exists A_0 \subseteq A,\,
     A_0 \ll C \land A \setminus A_0 \hookrightarrow B$, and the symmetric equivalence version.
   - $A \oplus C \hookrightarrow B \oplus (2 \times C) \implies A \hookrightarrow B \oplus C$, and
     more generally $A \oplus (m \times C) \hookrightarrow B \oplus (n \times C) \implies
     A \hookrightarrow B \oplus ((n - m) \times C)$ for $m < n$.
   - Pre-swallowing and swallowing cancellation: for $n \ge 1$,
     $A \oplus (n \times C) \hookrightarrow B \oplus (n \times C) \implies
     A \oplus C \hookrightarrow B \oplus C$ (and similarly for equivalences),
     $A \ll n \times C \implies A \ll C$, and the
     Euclidean remainder lemma for $A \oplus (m \times C) \simeq n \times C$ ($m < n$).
3. **Finite division and Euclidean cancellation**:
   - For $n \ge 1$, $n \times A \hookrightarrow n \times B \implies A \hookrightarrow B$
     (`Function.Embedding.fin_mul_cancel`) and $n \times A \simeq n \times B \implies A \simeq B$
     (`Equiv.fin_mul_cancel`), together with Conway--Doyle cancellation
     ($n \times A \hookrightarrow n \times B \land B \hookrightarrow A \implies A \simeq B$).
   - Tarski--Lindenbaum Euclidean division: if $m \times A \simeq n \times B$ with
     $\gcd(m, n) = d \ge 1$, there exists $R$ with $A \simeq (n / d) \times R$ and
     $B \simeq (m / d) \times R$.

## Main declarations

- `Set.Swallows`, `Set.swallows_def`, `Set.swallows_iff`, `Set.swallows_iff_prod_nat`,
  `Set.Swallows.sum_equiv`, `Set.Swallows.sum`, `Set.Swallows.sigma_fin`, `Set.Swallows.prod_fin`
- `Function.Embedding.sum_cancel_right_sub`, `Equiv.sum_cancel_right_sub`,
  `Function.Embedding.add_cancel_two_mul`, `Function.Embedding.add_mul_fin_le`,
  `Function.Embedding.add_mul_fin_cancel_le`, `Equiv.add_mul_fin_cancel`,
  `Set.Swallows.of_fin_mul_right`, `Equiv.add_mul_fin_remainder`,
  `Function.Embedding.conway_doyle_cancel`
- `Function.Embedding.fin_mul_cancel`, `Equiv.fin_mul_cancel`,
  `Equiv.euclidean_division_coprime`, `Equiv.euclidean_division`,
  `Cardinal.mul_nat_cancel_le`, `Cardinal.mul_nat_cancel`

## References

* Peter G. Doyle, Cecil Qiu, *Division by four*, arXiv:1504.01402 (2015) (source licensed under
  CC-PDDC).
-/

@[expose] public section

open Function Set
open scoped Cardinal

universe u v w u₁ u₂ v₁ v₂

/-! ### 1. Cardinal Swallowing and Hilbert's Hotel -/

namespace Set

/-- `Set.Swallows A B` ($A \ll B$) means that $A$ can be absorbed into $B$, i.e., there exists an
injection $A \oplus B \hookrightarrow B$. -/
def Swallows (A : Type u) (B : Type v) : Prop :=
  Nonempty (A ⊕ B ↪ B)

/-- Definitional unfolding of `Set.Swallows`. -/
theorem swallows_def (A : Type u) (B : Type v) :
    Swallows A B = Nonempty (A ⊕ B ↪ B) :=
  rfl

/-- Logical equivalence unfolding `Set.Swallows`. -/
@[grind =]
theorem swallows_iff {A : Type u} {B : Type v} :
    Swallows A B ↔ Nonempty (A ⊕ B ↪ B) :=
  Iff.rfl

@[simp]
theorem swallows_empty (B : Type v) : Swallows Empty B :=
  ⟨(Equiv.emptySum Empty B).toEmbedding⟩

@[simp]
theorem swallows_pempty (B : Type v) : Swallows PEmpty B :=
  ⟨(Equiv.emptySum PEmpty B).toEmbedding⟩

/-- Left monotonicity of `Set.Swallows` along embeddings. -/
theorem Swallows.mono_left {A₁ : Type u₁} {A₂ : Type u₂} {B : Type v}
    (hB : Swallows A₂ B) (f : A₁ ↪ A₂) : Swallows A₁ B := by
  obtain ⟨g⟩ := hB
  exact ⟨(Embedding.sumMap f (Embedding.refl B)).trans g⟩

/-- By Cantor--Bernstein, $A \ll B$ implies $A \oplus B \simeq B$. -/
theorem Swallows.sum_equiv {A : Type u} {B : Type v} (h : Swallows A B) :
    Nonempty (A ⊕ B ≃ B) := by
  obtain ⟨f⟩ := h
  exact Embedding.antisymm f Embedding.inr

private def hotelChain {A : Type u} {B : Type v} (f : A ⊕ B ↪ B) (a : A) : ℕ → B
  | 0 => f (Sum.inl a)
  | k + 1 => f (Sum.inr (hotelChain f a k))

private lemma hotelChain_injective {A : Type u} {B : Type v} (f : A ⊕ B ↪ B) :
    Injective (fun p : A × ℕ ↦ hotelChain f p.1 p.2) := by
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero =>
      simp only [hotelChain] at h
      cases Sum.inl.inj (f.injective h)
      rfl
    | succ m₂ =>
      simp only [hotelChain] at h
      exact absurd (f.injective h) (by simp)
  | succ m₁ ih =>
    cases k₂ with
    | zero =>
      simp only [hotelChain] at h
      exact absurd (f.injective h) (by simp)
    | succ m₂ =>
      simp only [hotelChain] at h
      have hm : hotelChain f a₁ m₁ = hotelChain f a₂ m₂ := Sum.inr.inj (f.injective h)
      obtain ⟨rfl, rfl⟩ := @ih m₂ hm
      rfl

/-- **Hilbert's Hotel characterization**: $A \ll B$ if and only if $B$ contains pairwise disjoint
infinite sequences indexed by $A$, i.e. $A \times \mathbb{N} \hookrightarrow B$. -/
@[grind =]
theorem swallows_iff_prod_nat {A : Type u} {B : Type v} :
    Swallows A B ↔ Nonempty (A × ℕ ↪ B) := by
  classical
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨fun p ↦ hotelChain f p.1 p.2, hotelChain_injective f⟩⟩
  · rintro ⟨φ⟩
    let g : A ⊕ B → B := fun
      | Sum.inl a => φ (a, 0)
      | Sum.inr b =>
        if h : ∃ p : A × ℕ, φ p = b then
          let p := Classical.choose h
          φ (p.1, p.2 + 1)
        else b
    refine ⟨⟨g, fun x y hxy ↦ ?_⟩⟩
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · simp only [g] at hxy
      obtain ⟨rfl, _⟩ := Prod.ext_iff.mp (φ.injective hxy)
      rfl
    · simp only [g] at hxy
      split_ifs at hxy with h₂
      · exact absurd (Prod.ext_iff.mp (φ.injective hxy)).2 (Nat.zero_ne_add_one _)
      · exact absurd ⟨(a₁, 0), hxy⟩ h₂
    · simp only [g] at hxy
      split_ifs at hxy with h₁
      · exact absurd (Prod.ext_iff.mp (φ.injective hxy)).2 (Nat.add_one_ne_zero _)
      · exact absurd ⟨(a₂, 0), hxy.symm⟩ h₁
    · simp only [g] at hxy
      by_cases h₁ : ∃ p : A × ℕ, φ p = b₁ <;> by_cases h₂ : ∃ p : A × ℕ, φ p = b₂
      · simp only [h₁, h₂, ↓reduceDIte] at hxy
        have hp := φ.injective hxy
        have hp1 : Classical.choose h₁ = Classical.choose h₂ :=
          Prod.ext (Prod.ext_iff.mp hp).1 (Nat.succ.inj (Prod.ext_iff.mp hp).2)
        rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, hp1]
      · simp only [h₁, h₂, ↓reduceDIte] at hxy
        exact absurd ⟨((Classical.choose h₁).1, (Classical.choose h₁).2 + 1), hxy⟩ h₂
      · simp only [h₁, h₂, ↓reduceDIte] at hxy
        exact absurd ⟨((Classical.choose h₂).1, (Classical.choose h₂).2 + 1), hxy.symm⟩ h₁
      · simp only [h₁, h₂, ↓reduceDIte] at hxy
        rw [hxy]

/-- Right monotonicity of `Set.Swallows` along embeddings. -/
theorem Swallows.mono_right {A : Type u} {B₁ : Type v₁} {B₂ : Type v₂}
    (hA : Swallows A B₁) (g : B₁ ↪ B₂) : Swallows A B₂ := by
  obtain ⟨φ⟩ := swallows_iff_prod_nat.mp hA
  exact swallows_iff_prod_nat.mpr ⟨φ.trans g⟩

/-- Equivalence invariance of `Set.Swallows`. -/
@[constructive_zf]
theorem Swallows.congr {A₁ : Type u₁} {A₂ : Type u₂} {B₁ : Type v₁} {B₂ : Type v₂}
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) : Swallows A₁ B₁ ↔ Swallows A₂ B₂ :=
  (Equiv.embeddingCongr (Equiv.sumCongr eA eB) eB).nonempty_congr

/-- Swallowing is closed under binary disjoint unions. -/
theorem Swallows.sum {A₁ : Type u₁} {A₂ : Type u₂} {B : Type v}
    (h₁ : Swallows A₁ B) (h₂ : Swallows A₂ B) : Swallows (A₁ ⊕ A₂) B := by
  obtain ⟨f₁⟩ := h₁
  obtain ⟨f₂⟩ := h₂
  exact ⟨((Equiv.sumAssoc A₁ A₂ B).toEmbedding.trans
    (Embedding.sumMap (Embedding.refl A₁) f₂)).trans f₁⟩

/-- Swallowing is closed under finite indexed disjoint unions. -/
@[constructive_zf]
theorem Swallows.sigma_fin {n : ℕ} {A : Fin n → Type u} {B : Type v}
    (h : ∀ i, Swallows (A i) B) : Swallows ((i : Fin n) × A i) B := by
  induction n with
  | zero =>
    have e : ((i : Fin 0) × A i) ≃ Empty :=
      ⟨fun x ↦ Fin.elim0 x.1, fun e ↦ Empty.elim e, fun x ↦ Fin.elim0 x.1, fun e ↦ Empty.elim e⟩
    exact (Swallows.congr e (Equiv.refl B)).mpr (swallows_empty B)
  | succ m ih =>
    have e : ((i : Fin (m + 1)) × A i) ≃ A 0 ⊕ ((j : Fin m) × A j.succ) :=
      { toFun := fun ⟨⟨k, hk⟩, x⟩ ↦
          match k, hk with
          | 0, _ => Sum.inl x
          | j + 1, hj => Sum.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, x⟩
        invFun := fun
          | Sum.inl x => ⟨0, x⟩
          | Sum.inr ⟨j, y⟩ => ⟨j.succ, y⟩
        left_inv := by
          rintro ⟨⟨k, hk⟩, x⟩
          cases k with
          | zero => rfl
          | succ j => rfl
        right_inv := fun
          | Sum.inl _ => rfl
          | Sum.inr ⟨_, _⟩ => rfl }
    exact (Swallows.congr e (Equiv.refl B)).mpr
      ((h 0).sum (ih (fun j ↦ h j.succ)))

/-- If $A \ll B$, then $n \times A \ll B$ for every $n \in \mathbb{N}$. -/
@[constructive_zf]
theorem Swallows.prod_fin {n : ℕ} {A : Type u} {B : Type v} (h : Swallows A B) :
    Swallows (Fin n × A) B := by
  have e : (Fin n × A) ≃ ((_ : Fin n) × A) := (Equiv.sigmaEquivProd (Fin n) A).symm
  exact (Swallows.congr e (Equiv.refl B)).mpr (Swallows.sigma_fin (fun _ ↦ h))

/-- Positive benchmark: $\mathbb{N}$ swallows $\mathbb{N}$. -/
theorem swallows_nat_nat : Swallows ℕ ℕ :=
  ⟨⟨Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1), by
    rintro (a | b) (c | d) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (by omega)
    · omega
    · omega
    · exact congrArg Sum.inr (by omega)⟩⟩

/-- Negative benchmark: a nonempty type cannot be swallowed by a finite type `Fin n`. -/
theorem not_swallows_unit_fin (n : ℕ) : ¬ Swallows Unit (Fin n) := by
  rintro ⟨f⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  simp at hcard

end Set

/-! ### 2. Tarski--Lindenbaum Subtraction and Pre-Swallowing Laws -/

section Cancellation

private def cancelStep {A : Type u} {B : Type v} {C : Type w}
    (f : A ⊕ C → B ⊕ C) (x : A ⊕ C) : ℕ → B ⊕ C
  | 0 => f x
  | k + 1 =>
    match cancelStep f x k with
    | Sum.inl b => Sum.inl b
    | Sum.inr c => f (Sum.inr c)

private lemma cancelStep_succ_of_inr {A : Type u} {B : Type v} {C : Type w}
    (f : A ⊕ C → B ⊕ C) {x : A ⊕ C} {c : C} (hx : f x = Sum.inr c) (k : ℕ) :
    cancelStep f x (k + 1) = cancelStep f (Sum.inr c) k := by
  induction k with
  | zero => simp [cancelStep, hx]
  | succ k ih =>
    conv_lhs => rw [cancelStep, ih]
    rfl

private lemma cancelStep_back_inj {A : Type u} {B : Type v} {C : Type w}
    {f : A ⊕ C → B ⊕ C} (hf : Injective f)
    {a₁ a₂ : A} {k₁ k₂ : ℕ}
    (h₁ : ∀ j < k₁, ∃ c, cancelStep f (Sum.inl a₁) j = Sum.inr c)
    (h₂ : ∀ j < k₂, ∃ c, cancelStep f (Sum.inl a₂) j = Sum.inr c)
    (heq : cancelStep f (Sum.inl a₁) k₁ = cancelStep f (Sum.inl a₂) k₂) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero =>
      simp only [cancelStep] at heq
      exact ⟨Sum.inl.inj (hf heq), rfl⟩
    | succ m₂ =>
      obtain ⟨c₂, hc₂⟩ := h₂ m₂ (Nat.lt_succ_self m₂)
      simp only [cancelStep, hc₂] at heq
      exact absurd (hf heq) (by simp)
  | succ m₁ ih =>
    cases k₂ with
    | zero =>
      obtain ⟨c₁, hc₁⟩ := h₁ m₁ (Nat.lt_succ_self m₁)
      simp only [cancelStep, hc₁] at heq
      exact absurd (hf heq) (by simp)
    | succ m₂ =>
      obtain ⟨c₁, hc₁⟩ := h₁ m₁ (Nat.lt_succ_self m₁)
      obtain ⟨c₂, hc₂⟩ := h₂ m₂ (Nat.lt_succ_self m₂)
      simp only [cancelStep, hc₁, hc₂] at heq
      have hcc : cancelStep f (Sum.inl a₁) m₁ = cancelStep f (Sum.inl a₂) m₂ := by
        rw [hc₁, hc₂]
        exact congrArg Sum.inr (Sum.inr.inj (hf heq))
      obtain ⟨rfl, rfl⟩ := @ih m₂
        (fun j hj ↦ h₁ j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ h₂ j (Nat.lt_succ_of_lt hj)) hcc
      exact ⟨rfl, rfl⟩

/-- **Tarski subtraction lemma (embedding form)**: if $A \oplus C \hookrightarrow B \oplus C$,
there exists $A_0 \subseteq A$ with $A_0 \ll C$ and $A \setminus A_0 \hookrightarrow B$. -/
theorem Function.Embedding.sum_cancel_right_sub {A : Type u} {B : Type v} {C : Type w}
    (f : A ⊕ C ↪ B ⊕ C) :
    ∃ A₀ : Set A, Set.Swallows A₀ C ∧ Nonempty (↥A₀ᶜ ↪ B) := by
  classical
  let A₀ : Set A := { a : A | ∀ k : ℕ, ∃ c : C, cancelStep f (Sum.inl a) k = Sum.inr c }
  refine ⟨A₀, ?_, ?_⟩
  · rw [Set.swallows_iff_prod_nat]
    have hchain : ∀ p : A₀ × ℕ, ∃ c : C, cancelStep f (Sum.inl p.1.val) p.2 = Sum.inr c :=
      fun p ↦ p.1.property p.2
    refine ⟨⟨fun p ↦ Classical.choose (hchain p), ?_⟩⟩
    rintro ⟨⟨a₁, ha₁⟩, k₁⟩ ⟨⟨a₂, ha₂⟩, k₂⟩ hc
    dsimp only at hc
    have heq : cancelStep f (Sum.inl a₁) k₁ = cancelStep f (Sum.inl a₂) k₂ := by
      rw [Classical.choose_spec (hchain (⟨a₁, ha₁⟩, k₁)),
        Classical.choose_spec (hchain (⟨a₂, ha₂⟩, k₂)), hc]
    obtain ⟨rfl, rfl⟩ := cancelStep_back_inj f.injective
      (fun j _ ↦ ha₁ j) (fun j _ ↦ ha₂ j) heq
    rfl
  · have hex : ∀ a : ↥A₀ᶜ, ∃ k : ℕ, ∃ b : B, cancelStep f (Sum.inl a.val) k = Sum.inl b := by
      rintro ⟨a, ha⟩
      by_contra hnone
      push Not at hnone
      apply ha
      intro k
      cases hk : cancelStep f (Sum.inl a) k with
      | inl b => exact absurd hk (hnone k b)
      | inr c => exact ⟨c, rfl⟩
    let minK : ↥A₀ᶜ → ℕ := fun a ↦ Nat.find (hex a)
    have hminK : ∀ a : ↥A₀ᶜ, ∃ b : B, cancelStep f (Sum.inl a.val) (minK a) = Sum.inl b :=
      fun a ↦ Nat.find_spec (hex a)
    have hltK : ∀ (a : ↥A₀ᶜ) {j : ℕ}, j < minK a →
        ∃ c : C, cancelStep f (Sum.inl a.val) j = Sum.inr c := by
      intro a j hj
      cases hcj : cancelStep f (Sum.inl a.val) j with
      | inl b => exact absurd ⟨b, hcj⟩ (Nat.find_min (hex a) hj)
      | inr c => exact ⟨c, rfl⟩
    refine ⟨⟨fun a ↦ Classical.choose (hminK a), ?_⟩⟩
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hb
    dsimp only at hb
    have heq : cancelStep f (Sum.inl a₁) (minK ⟨a₁, ha₁⟩) =
        cancelStep f (Sum.inl a₂) (minK ⟨a₂, ha₂⟩) := by
      rw [Classical.choose_spec (hminK ⟨a₁, ha₁⟩),
        Classical.choose_spec (hminK ⟨a₂, ha₂⟩), hb]
    obtain ⟨rfl, _⟩ := cancelStep_back_inj f.injective
      (fun j hj ↦ hltK ⟨a₁, ha₁⟩ hj) (fun j hj ↦ hltK ⟨a₂, ha₂⟩ hj) heq
    rfl

private lemma cancelStep_equiv_reverse {X : Type u} {Y : Type v} {C : Type w}
    (e : X ⊕ C ≃ Y ⊕ C) :
    ∀ (k : ℕ) (x : X ⊕ C) (y : Y ⊕ C),
      (∀ j < k, ∃ c : C, cancelStep e x j = Sum.inr c) →
      cancelStep e x k = y →
      cancelStep e.symm y k = x ∧
        (∀ j < k, ∃ c : C, cancelStep e.symm y j = Sum.inr c) := by
  intro k
  induction k with
  | zero =>
    intro x y _ hxy
    simp only [cancelStep] at hxy ⊢
    exact ⟨e.symm_apply_eq.mpr hxy.symm, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    intro x y hlt hxy
    obtain ⟨c₀, hc₀⟩ := hlt 0 (Nat.zero_lt_succ m)
    simp only [cancelStep] at hc₀
    have hxy' : cancelStep e (Sum.inr c₀) m = y := by
      rw [← cancelStep_succ_of_inr e hc₀ m]
      exact hxy
    have hlt' : ∀ j < m, ∃ c : C, cancelStep e (Sum.inr c₀) j = Sum.inr c := by
      intro j hj
      rw [← cancelStep_succ_of_inr e hc₀ j]
      exact hlt (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨hrev, hrev_lt⟩ := ih (Sum.inr c₀) y hlt' hxy'
    refine ⟨?_, ?_⟩
    · simp only [cancelStep, hrev]
      exact e.symm_apply_eq.mpr hc₀.symm
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · exact hrev_lt j hjm
      · exact ⟨c₀, hrev⟩

/-- **Tarski subtraction lemma (equivalence form)**: if $A \oplus C \simeq B \oplus C$, there
exist $A_0 \subseteq A$ and $B_0 \subseteq B$ with $A_0, B_0 \ll C$ and
$A \setminus A_0 \simeq B \setminus B_0$. -/
theorem Equiv.sum_cancel_right_sub {A : Type u} {B : Type v} {C : Type w}
    (e : A ⊕ C ≃ B ⊕ C) :
    ∃ (A₀ : Set A) (B₀ : Set B),
      Set.Swallows A₀ C ∧ Set.Swallows B₀ C ∧ Nonempty (↥A₀ᶜ ≃ ↥B₀ᶜ) := by
  classical
  let A₀ : Set A := { a : A | ∀ k : ℕ, ∃ c : C, cancelStep e (Sum.inl a) k = Sum.inr c }
  let B₀ : Set B := { b : B | ∀ k : ℕ, ∃ c : C, cancelStep e.symm (Sum.inl b) k = Sum.inr c }
  have hswA : Set.Swallows A₀ C := by
    rw [Set.swallows_iff_prod_nat]
    have hch : ∀ p : A₀ × ℕ, ∃ c : C, cancelStep e (Sum.inl p.1.val) p.2 = Sum.inr c :=
      fun p ↦ p.1.property p.2
    refine ⟨⟨fun p ↦ Classical.choose (hch p), ?_⟩⟩
    rintro ⟨⟨a₁, ha₁⟩, k₁⟩ ⟨⟨a₂, ha₂⟩, k₂⟩ hc
    dsimp only at hc
    have heq : cancelStep e (Sum.inl a₁) k₁ = cancelStep e (Sum.inl a₂) k₂ := by
      rw [Classical.choose_spec (hch (⟨a₁, ha₁⟩, k₁)),
        Classical.choose_spec (hch (⟨a₂, ha₂⟩, k₂)), hc]
    obtain ⟨rfl, rfl⟩ := cancelStep_back_inj e.injective
      (fun j _ ↦ ha₁ j) (fun j _ ↦ ha₂ j) heq
    rfl
  have hswB : Set.Swallows B₀ C := by
    rw [Set.swallows_iff_prod_nat]
    have hch : ∀ p : B₀ × ℕ, ∃ c : C, cancelStep e.symm (Sum.inl p.1.val) p.2 = Sum.inr c :=
      fun p ↦ p.1.property p.2
    refine ⟨⟨fun p ↦ Classical.choose (hch p), ?_⟩⟩
    rintro ⟨⟨b₁, hb₁⟩, k₁⟩ ⟨⟨b₂, hb₂⟩, k₂⟩ hc
    dsimp only at hc
    have heq : cancelStep e.symm (Sum.inl b₁) k₁ = cancelStep e.symm (Sum.inl b₂) k₂ := by
      rw [Classical.choose_spec (hch (⟨b₁, hb₁⟩, k₁)),
        Classical.choose_spec (hch (⟨b₂, hb₂⟩, k₂)), hc]
    obtain ⟨rfl, rfl⟩ := cancelStep_back_inj e.symm.injective
      (fun j _ ↦ hb₁ j) (fun j _ ↦ hb₂ j) heq
    rfl
  have hexA : ∀ a : ↥A₀ᶜ, ∃ k : ℕ, ∃ b : B, cancelStep e (Sum.inl a.val) k = Sum.inl b := by
    rintro ⟨a, ha⟩
    by_contra hnone
    push Not at hnone
    apply ha
    intro k
    cases hk : cancelStep e (Sum.inl a) k with
    | inl b => exact absurd hk (hnone k b)
    | inr c => exact ⟨c, rfl⟩
  have hexB : ∀ b : ↥B₀ᶜ, ∃ k : ℕ, ∃ a : A, cancelStep e.symm (Sum.inl b.val) k = Sum.inl a := by
    rintro ⟨b, hb⟩
    by_contra hnone
    push Not at hnone
    apply hb
    intro k
    cases hk : cancelStep e.symm (Sum.inl b) k with
    | inl a => exact absurd hk (hnone k a)
    | inr c => exact ⟨c, rfl⟩
  let kA : ↥A₀ᶜ → ℕ := fun a ↦ Nat.find (hexA a)
  have hkA : ∀ a : ↥A₀ᶜ, ∃ b : B, cancelStep e (Sum.inl a.val) (kA a) = Sum.inl b :=
    fun a ↦ Nat.find_spec (hexA a)
  have hkA_lt : ∀ (a : ↥A₀ᶜ) {j : ℕ}, j < kA a →
      ∃ c : C, cancelStep e (Sum.inl a.val) j = Sum.inr c := by
    intro a j hj
    cases hcj : cancelStep e (Sum.inl a.val) j with
    | inl b => exact absurd ⟨b, hcj⟩ (Nat.find_min (hexA a) hj)
    | inr c => exact ⟨c, rfl⟩
  let kB : ↥B₀ᶜ → ℕ := fun b ↦ Nat.find (hexB b)
  have hkB : ∀ b : ↥B₀ᶜ, ∃ a : A, cancelStep e.symm (Sum.inl b.val) (kB b) = Sum.inl a :=
    fun b ↦ Nat.find_spec (hexB b)
  have hkB_lt : ∀ (b : ↥B₀ᶜ) {j : ℕ}, j < kB b →
      ∃ c : C, cancelStep e.symm (Sum.inl b.val) j = Sum.inr c := by
    intro b j hj
    cases hcj : cancelStep e.symm (Sum.inl b.val) j with
    | inl a => exact absurd ⟨a, hcj⟩ (Nat.find_min (hexB b) hj)
    | inr c => exact ⟨c, rfl⟩
  have hmemB : ∀ a : ↥A₀ᶜ, Classical.choose (hkA a) ∉ B₀ := by
    intro a hb
    let b := Classical.choose (hkA a)
    obtain ⟨hrev, _⟩ := cancelStep_equiv_reverse e (kA a) (Sum.inl a.val) (Sum.inl b)
      (fun j hj ↦ hkA_lt a hj) (Classical.choose_spec (hkA a))
    obtain ⟨c, hc⟩ := hb (kA a)
    rw [hrev] at hc
    exact absurd hc (by simp)
  have hmemA : ∀ b : ↥B₀ᶜ, Classical.choose (hkB b) ∉ A₀ := by
    intro b ha
    let a := Classical.choose (hkB b)
    obtain ⟨hrev, _⟩ := cancelStep_equiv_reverse e.symm (kB b) (Sum.inl b.val) (Sum.inl a)
      (fun j hj ↦ hkB_lt b hj) (Classical.choose_spec (hkB b))
    obtain ⟨c, hc⟩ := ha (kB b)
    rw [e.symm_symm] at hrev
    rw [hrev] at hc
    exact absurd hc (by simp)
  let fwd : ↥A₀ᶜ → ↥B₀ᶜ := fun a ↦ ⟨Classical.choose (hkA a), hmemB a⟩
  let inv : ↥B₀ᶜ → ↥A₀ᶜ := fun b ↦ ⟨Classical.choose (hkB b), hmemA b⟩
  refine ⟨A₀, B₀, hswA, hswB, ⟨⟨fwd, inv, fun a ↦ ?_, fun b ↦ ?_⟩⟩⟩
  · obtain ⟨hrev, hrev_lt⟩ := cancelStep_equiv_reverse e (kA a) (Sum.inl a.val)
      (Sum.inl (fwd a).val) (fun j hj ↦ hkA_lt a hj) (Classical.choose_spec (hkA a))
    have hb_spec :
        cancelStep e.symm (Sum.inl (fwd a).val) (kB (fwd a)) = Sum.inl (inv (fwd a)).val :=
      Classical.choose_spec (hkB (fwd a))
    have hk_eq : kB (fwd a) = kA a := by
      rcases lt_trichotomy (kB (fwd a)) (kA a) with hlt | heq | hgt
      · obtain ⟨c, hc⟩ := hrev_lt (kB (fwd a)) hlt
        rw [hb_spec] at hc
        cases hc
      · exact heq
      · obtain ⟨c, hc⟩ := hkB_lt (fwd a) hgt
        rw [hrev] at hc
        cases hc
    rw [hk_eq] at hb_spec
    exact Subtype.ext (Sum.inl.inj (hb_spec.symm.trans hrev))
  · obtain ⟨hrev, hrev_lt⟩ := cancelStep_equiv_reverse e.symm (kB b) (Sum.inl b.val)
      (Sum.inl (inv b).val) (fun j hj ↦ hkB_lt b hj) (Classical.choose_spec (hkB b))
    rw [e.symm_symm] at hrev hrev_lt
    have ha_spec :
        cancelStep e (Sum.inl (inv b).val) (kA (inv b)) = Sum.inl (fwd (inv b)).val :=
      Classical.choose_spec (hkA (inv b))
    have hk_eq : kA (inv b) = kB b := by
      rcases lt_trichotomy (kA (inv b)) (kB b) with hlt | heq | hgt
      · obtain ⟨c, hc⟩ := hrev_lt (kA (inv b)) hlt
        rw [ha_spec] at hc
        cases hc
      · exact heq
      · obtain ⟨c, hc⟩ := hkA_lt (inv b) hgt
        rw [hrev] at hc
        cases hc
    rw [hk_eq] at ha_spec
    exact Subtype.ext (Sum.inl.inj (ha_spec.symm.trans hrev))

private def finZeroEquivEmpty (C : Type u) : (Fin 0 × C) ≃ Empty :=
  ⟨fun p ↦ Fin.elim0 p.1, fun e ↦ Empty.elim e, fun p ↦ Fin.elim0 p.1, fun e ↦ Empty.elim e⟩

private def finSuccEquivSum (n : ℕ) (C : Type u) : (Fin (n + 1) × C) ≃ C ⊕ (Fin n × C) :=
  { toFun := fun ⟨⟨k, hk⟩, c⟩ ↦
      match k, hk with
      | 0, _ => Sum.inl c
      | j + 1, hj => Sum.inr (⟨j, Nat.lt_of_succ_lt_succ hj⟩, c)
    invFun := fun
      | Sum.inl c => (0, c)
      | Sum.inr (j, d) => (j.succ, d)
    left_inv := by
      rintro ⟨⟨k, hk⟩, c⟩
      cases k with
      | zero => rfl
      | succ j => rfl
    right_inv := fun
      | Sum.inl _ => rfl
      | Sum.inr (_, _) => rfl }

private def finOneEquivSelf (C : Type u) : (Fin 1 × C) ≃ C :=
  (finSuccEquivSum 0 C).trans
    ((Equiv.sumCongr (Equiv.refl C) (finZeroEquivEmpty C)).trans (Equiv.sumEmpty C Empty))

private def finTwoEquivSum (C : Type u) : (Fin 2 × C) ≃ C ⊕ C :=
  (finSuccEquivSum 1 C).trans (Equiv.sumCongr (Equiv.refl C) (finOneEquivSelf C))

private def finAddEquivSum (m n : ℕ) (C : Type u) :
    (Fin (m + n) × C) ≃ (Fin m × C) ⊕ (Fin n × C) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl C)).trans
    (Equiv.sumProdDistrib (Fin m) (Fin n) C)

/-- If $A \oplus C \hookrightarrow B \oplus (2 \times C)$, then $A \hookrightarrow B \oplus C$. -/
theorem Function.Embedding.add_cancel_two_mul {A : Type u} {B : Type v} {C : Type w}
    (h : Nonempty (A ⊕ C ↪ B ⊕ (Fin 2 × C))) :
    Nonempty (A ↪ B ⊕ C) := by
  classical
  obtain ⟨f⟩ := h
  let e : B ⊕ (Fin 2 × C) ≃ (B ⊕ C) ⊕ C :=
    (Equiv.sumCongr (Equiv.refl B) (finTwoEquivSum C)).trans (Equiv.sumAssoc B C C).symm
  obtain ⟨A₀, hsw, ⟨g⟩⟩ := (f.trans e.toEmbedding).sum_cancel_right_sub
  obtain ⟨hsw_emb⟩ := hsw
  let eA : A ≃ ↥A₀ᶜ ⊕ ↥A₀ :=
    (Equiv.Set.sumCompl A₀).symm.trans (Equiv.sumComm ↥A₀ ↥A₀ᶜ)
  let step1 : A ↪ (B ⊕ C) ⊕ ↥A₀ := eA.toEmbedding.trans (Embedding.sumMap g (Embedding.refl ↥A₀))
  let step2 : (B ⊕ C) ⊕ ↥A₀ ↪ B ⊕ (↥A₀ ⊕ C) :=
    ((Equiv.sumAssoc B C ↥A₀).trans
      (Equiv.sumCongr (Equiv.refl B) (Equiv.sumComm C ↥A₀))).toEmbedding
  let step3 : B ⊕ (↥A₀ ⊕ C) ↪ B ⊕ C := Embedding.sumMap (Embedding.refl B) hsw_emb
  exact ⟨(step1.trans step2).trans step3⟩

private theorem add_mul_fin_le_aux {m n : ℕ} {A : Type (max u w)} {B : Type v} {C : Type w}
    (hmn : m < n) (h : Nonempty (A ⊕ (Fin m × C) ↪ B ⊕ (Fin n × C))) :
    Nonempty (A ↪ B ⊕ (Fin (n - m) × C)) := by
  induction m generalizing n A B with
  | zero =>
    obtain ⟨f⟩ := h
    have e0 : A ≃ A ⊕ (Fin 0 × C) :=
      (Equiv.sumEmpty A Empty).symm.trans
        (Equiv.sumCongr (Equiv.refl A) (finZeroEquivEmpty C).symm)
    simpa using ⟨e0.toEmbedding.trans f⟩
  | succ m ih =>
    have hmn' : m < n := Nat.lt_of_succ_lt hmn
    have hnm2 : 2 ≤ n - m := by omega
    obtain ⟨f⟩ := h
    have eL : (A ⊕ C) ⊕ (Fin m × C) ≃ A ⊕ (Fin (m + 1) × C) :=
      (Equiv.sumAssoc A C (Fin m × C)).trans
        (Equiv.sumCongr (Equiv.refl A) (finSuccEquivSum m C).symm)
    obtain ⟨g⟩ := ih hmn' ⟨eL.toEmbedding.trans f⟩
    have hsplit : n - m = (n - (m + 1) - 1) + 2 := by omega
    have eR : B ⊕ (Fin (n - m) × C) ≃ (B ⊕ (Fin (n - (m + 1) - 1) × C)) ⊕ (Fin 2 × C) := by
      refine (Equiv.sumCongr (Equiv.refl B) ?_).trans
        (Equiv.sumAssoc B (Fin (n - (m + 1) - 1) × C) (Fin 2 × C)).symm
      rw [hsplit]
      exact finAddEquivSum (n - (m + 1) - 1) 2 C
    obtain ⟨k⟩ := Function.Embedding.add_cancel_two_mul ⟨g.trans eR.toEmbedding⟩
    have hsplit2 : n - (m + 1) = (n - (m + 1) - 1) + 1 := by omega
    have eOut : (B ⊕ (Fin (n - (m + 1) - 1) × C)) ⊕ C ≃ B ⊕ (Fin (n - (m + 1)) × C) := by
      refine (Equiv.sumAssoc B (Fin (n - (m + 1) - 1) × C) C).trans
        (Equiv.sumCongr (Equiv.refl B) ?_)
      refine (Equiv.sumCongr (Equiv.refl (Fin (n - (m + 1) - 1) × C))
        (finOneEquivSelf C).symm).trans ?_
      rw [hsplit2]
      exact (finAddEquivSum (n - (m + 1) - 1) 1 C).symm
    exact ⟨k.trans eOut.toEmbedding⟩

/-- **Tarski's inequality cancellation**: for $m < n$, if
$A \oplus (m \times C) \hookrightarrow B \oplus (n \times C)$, then
$A \hookrightarrow B \oplus ((n - m) \times C)$. -/
theorem Function.Embedding.add_mul_fin_le {m n : ℕ} {A : Type u} {B : Type v} {C : Type w}
    (hmn : m < n) (h : Nonempty (A ⊕ (Fin m × C) ↪ B ⊕ (Fin n × C))) :
    Nonempty (A ↪ B ⊕ (Fin (n - m) × C)) := by
  obtain ⟨f⟩ := h
  have f' : ULift.{w, u} A ⊕ (Fin m × C) ↪ B ⊕ (Fin n × C) :=
    (Equiv.sumCongr Equiv.ulift (Equiv.refl (Fin m × C))).toEmbedding.trans f
  obtain ⟨g⟩ := add_mul_fin_le_aux hmn ⟨f'⟩
  exact ⟨Equiv.ulift.symm.toEmbedding.trans g⟩

/-- **Pre-swallowing cancellation (embedding form)**: for $n \ge 1$,
$A \oplus (n \times C) \hookrightarrow B \oplus (n \times C) \implies A \oplus C \hookrightarrow
B \oplus C$. -/
theorem Function.Embedding.add_mul_fin_cancel_le {n : ℕ} {A : Type u} {B : Type v} {C : Type w}
    (hn : 1 ≤ n) (h : Nonempty (A ⊕ (Fin n × C) ↪ B ⊕ (Fin n × C))) :
    Nonempty (A ⊕ C ↪ B ⊕ C) := by
  obtain ⟨f⟩ := h
  have hn' : n = (n - 1) + 1 := by omega
  have eL : (A ⊕ C) ⊕ (Fin (n - 1) × C) ≃ A ⊕ (Fin n × C) := by
    refine (Equiv.sumAssoc A C (Fin (n - 1) × C)).trans
      (Equiv.sumCongr (Equiv.refl A) ?_)
    conv_rhs => rw [hn']
    exact (finSuccEquivSum (n - 1) C).symm
  obtain ⟨g⟩ := Function.Embedding.add_mul_fin_le (Nat.sub_lt hn Nat.zero_lt_one)
    ⟨eL.toEmbedding.trans f⟩
  have hn1 : n - (n - 1) = 1 := by omega
  have eR : B ⊕ (Fin (n - (n - 1)) × C) ≃ B ⊕ C := by
    rw [hn1]
    exact Equiv.sumCongr (Equiv.refl B) (finOneEquivSelf C)
  exact ⟨g.trans eR.toEmbedding⟩

/-- **Pre-swallowing cancellation (equivalence form)**: for $n \ge 1$,
$A \oplus (n \times C) \simeq B \oplus (n \times C) \implies A \oplus C \simeq B \oplus C$. -/
theorem Equiv.add_mul_fin_cancel {n : ℕ} {A : Type u} {B : Type v} {C : Type w}
    (hn : 1 ≤ n) (h : Nonempty (A ⊕ (Fin n × C) ≃ B ⊕ (Fin n × C))) :
    Nonempty (A ⊕ C ≃ B ⊕ C) := by
  obtain ⟨e⟩ := h
  obtain ⟨f₁⟩ := Function.Embedding.add_mul_fin_cancel_le hn ⟨e.toEmbedding⟩
  obtain ⟨f₂⟩ := Function.Embedding.add_mul_fin_cancel_le hn ⟨e.symm.toEmbedding⟩
  exact Embedding.antisymm f₁ f₂

/-- **Swallowing cancellation**: for $n \ge 1$, $A \ll n \times C \implies A \ll C$. -/
theorem Set.Swallows.of_fin_mul_right {n : ℕ} {A : Type u} {C : Type v}
    (hn : 1 ≤ n) (h : Set.Swallows A (Fin n × C)) : Set.Swallows A C := by
  obtain ⟨f⟩ := h
  have eR : (Fin n × C) ≃ Empty ⊕ (Fin n × C) := (Equiv.emptySum Empty (Fin n × C)).symm
  obtain ⟨g⟩ := Function.Embedding.add_mul_fin_cancel_le hn ⟨f.trans eR.toEmbedding⟩
  exact ⟨g.trans (Equiv.emptySum Empty C).toEmbedding⟩

/-- **Euclidean remainder lemma**: for $m < n$, if $A \oplus (m \times C) \simeq n \times C$,
there exists $E$ such that $A \oplus E \simeq (n - m) \times C$, $E \ll n \times C$, and
$E \ll C$. -/
theorem Equiv.add_mul_fin_remainder {m n : ℕ} {A : Type u} {C : Type v}
    (hmn : m < n) (h : Nonempty (A ⊕ (Fin m × C) ≃ Fin n × C)) :
    ∃ E : Type v,
      Nonempty (A ⊕ E ≃ Fin (n - m) × C) ∧ Set.Swallows E (Fin n × C) ∧ Set.Swallows E C := by
  classical
  obtain ⟨e⟩ := h
  have eR : (Fin n × C) ≃ Empty ⊕ (Fin n × C) := (Equiv.emptySum Empty (Fin n × C)).symm
  obtain ⟨f⟩ := Function.Embedding.add_mul_fin_le hmn ⟨e.toEmbedding.trans eR.toEmbedding⟩
  let g : A ↪ Fin (n - m) × C := f.trans (Equiv.emptySum Empty (Fin (n - m) × C)).toEmbedding
  let E : Type v := ↥(Set.range g)ᶜ
  have eAE : A ⊕ E ≃ Fin (n - m) × C :=
    (Equiv.sumCongr (Equiv.ofInjective g g.injective) (Equiv.refl E)).trans
      (Equiv.Set.sumCompl (Set.range g))
  have hsplit : n = (n - m) + m := by omega
  have eEnC : E ⊕ (Fin n × C) ≃ Fin n × C := by
    refine (Equiv.sumCongr (Equiv.refl E) e.symm).trans ?_
    refine (Equiv.sumAssoc E A (Fin m × C)).symm.trans ?_
    refine (Equiv.sumCongr ((Equiv.sumComm E A).trans eAE) (Equiv.refl (Fin m × C))).trans ?_
    conv_rhs => rw [hsplit]
    exact (finAddEquivSum (n - m) m C).symm
  have hswN : Set.Swallows E (Fin n × C) := ⟨eEnC.toEmbedding⟩
  have hswC : Set.Swallows E C := hswN.of_fin_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le m) hmn)
  exact ⟨E, ⟨eAE⟩, hswN, hswC⟩

end Cancellation

/-! ### 3. Choice-Free Finite Cardinal Division -/

section FiniteDivision

private def hasSpadeAt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (i : Fin (n + 1)) (b : B) : Prop :=
  ∃ a : A, f (0, a) = (i, b)

private noncomputable def leftmostSpade {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (b : B) (h : ∃ j : Fin (n + 1), hasSpadeAt f j b) :
    Fin (n + 1) :=
  let p : ∃ k : ℕ, ∃ hk : k < n + 1, hasSpadeAt f ⟨k, hk⟩ b :=
    ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
  ⟨@Nat.find _ (Classical.decPred _) p,
    (@Nat.find_spec _ (Classical.decPred _) p).1⟩

private lemma leftmostSpade_spec {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (b : B) (h : ∃ j : Fin (n + 1), hasSpadeAt f j b) :
    hasSpadeAt f (leftmostSpade f b h) b := by
  let p : ∃ k : ℕ, ∃ hk : k < n + 1, hasSpadeAt f ⟨k, hk⟩ b :=
    ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
  exact (@Nat.find_spec _ (Classical.decPred _) p).2

private noncomputable def shortSpotSwap {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × B) : Fin (n + 1) × B :=
  (@dite _ (¬ hasSpadeAt f 0 p.2 ∧ ∃ j : Fin (n + 1), hasSpadeAt f j p.2)
    (Classical.propDecidable _) (fun h ↦ Equiv.swap 0 (leftmostSpade f p.2 h.2) p.1)
    (fun _ ↦ p.1), p.2)

private lemma shortSpotSwap_self_of_hasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {i : Fin (n + 1)} {b : B}
    (h0 : hasSpadeAt f 0 b) :
    shortSpotSwap f (i, b) = (i, b) := by
  unfold shortSpotSwap
  dsimp only
  split_ifs with h
  · exact absurd h0 h.1
  · rfl

private lemma shortSpotSwap_leftmost_of_not {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {b : B}
    (h0 : ¬ hasSpadeAt f 0 b) (hex : ∃ j : Fin (n + 1), hasSpadeAt f j b) :
    shortSpotSwap f (leftmostSpade f b hex, b) = (0, b) := by
  unfold shortSpotSwap
  dsimp only
  split_ifs with h
  · rw [Equiv.swap_apply_right]
  · exact absurd ⟨h0, hex⟩ h

private lemma shortSpotSwap_involutive {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Involutive (shortSpotSwap f) := by
  rintro ⟨i, b⟩
  unfold shortSpotSwap
  dsimp only
  split_ifs with h₁ h₂
  · exact Prod.ext (DFunLike.congr_fun (Equiv.swap_swap 0 (leftmostSpade f b h₁.2)) i) rfl
  · exact absurd h₁ h₂
  · rfl

private noncomputable def shortShapeUp {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  shortSpotSwap f ∘ f

private lemma shortShapeUp_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) : Injective (shortShapeUp f) :=
  (shortSpotSwap_involutive f).injective.comp hf

private lemma shortShapeUp_eq_of_hasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} {a : A} {i : Fin (n + 1)} {b : B}
    (hfsa : f (s, a) = (i, b)) (h0 : hasSpadeAt f 0 b) :
    shortShapeUp f (s, a) = (i, b) := by
  rw [shortShapeUp, Function.comp_apply, hfsa, shortSpotSwap_self_of_hasSpadeAt_zero f h0]

private lemma shortShapeUp_inv {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (i : Fin (n + 1)) (b : B)
    (h : hasSpadeAt (shortShapeUp f) i b) :
    hasSpadeAt (shortShapeUp f) 0 b := by
  classical
  rcases h with ⟨a, ha⟩
  by_cases h0 : hasSpadeAt f 0 b
  · obtain ⟨a₀, ha₀⟩ := h0
    exact ⟨a₀, shortShapeUp_eq_of_hasSpadeAt_zero f ha₀ ⟨a₀, ha₀⟩⟩
  · have hb : (f (0, a)).2 = b := by
      simpa [shortShapeUp, shortSpotSwap] using congrArg Prod.snd ha
    have hex : ∃ j : Fin (n + 1), hasSpadeAt f j b :=
      ⟨(f (0, a)).1, a, Prod.ext rfl hb⟩
    obtain ⟨a₀, ha₀⟩ := leftmostSpade_spec f b hex
    refine ⟨a₀, ?_⟩
    rw [shortShapeUp, Function.comp_apply, ha₀, shortSpotSwap_leftmost_of_not f h0 hex]

private noncomputable def shortCardSwap {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) : Fin (n + 1) × A :=
  @dite _ (p.1 = 0) (Classical.propDecidable _)
    (fun _ ↦ @dite _ (hasSpadeAt g 0 (g (0, p.2)).2 ∧ (g (0, p.2)).1 ≠ 0)
      (Classical.propDecidable _)
      (fun h0 ↦ ((g (0, p.2)).1, Classical.choose h0.1))
      (fun _ ↦ p))
    (fun _ ↦ @dite _ (∃ (b : B) (a' : A),
        ∃ h0 : hasSpadeAt g 0 b, Classical.choose h0 = p.2 ∧ g (0, a') = (p.1, b))
      (Classical.propDecidable _)
      (fun ht ↦ (0, Classical.choose ht.choose_spec))
      (fun _ ↦ p))

private lemma shortCardSwap_good {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {a : A}
    (hz : (g (0, a)).1 = 0) :
    shortCardSwap g (0, a) = (0, a) := by
  unfold shortCardSwap
  dsimp only
  split_ifs with hs h0
  · exact absurd hz h0.2
  · rfl
  · exact absurd rfl hs
  · exact absurd rfl hs

private lemma shortCardSwap_bad {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {a : A}
    (h0 : hasSpadeAt g 0 (g (0, a)).2) (hne : (g (0, a)).1 ≠ 0) :
    shortCardSwap g (0, a) = ((g (0, a)).1, Classical.choose h0) := by
  unfold shortCardSwap
  dsimp only
  split_ifs with hs h0'
  · rfl
  · exact absurd ⟨h0, hne⟩ h0'
  · exact absurd rfl hs
  · exact absurd rfl hs

private lemma shortCardSwap_target {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    {s : Fin (n + 1)} (hs : s ≠ 0) {a a' : A} {b : B}
    (h0 : hasSpadeAt g 0 b) (hch : Classical.choose h0 = a) (hga' : g (0, a') = (s, b)) :
    shortCardSwap g (s, a) = (0, a') := by
  unfold shortCardSwap
  dsimp only
  split_ifs with hs' _ ht
  · exact absurd hs' hs
  · exact absurd hs' hs
  · obtain ⟨h0₁, hch₁, hga₁⟩ := Classical.choose_spec ht.choose_spec
    have hb_eq : ht.choose = b := by
      have heq : g (0, Classical.choose h0₁) = g (0, Classical.choose h0) :=
        congrArg (fun x ↦ g (0, x)) (hch₁.trans hch.symm)
      exact (Prod.ext_iff.mp ((Classical.choose_spec h0₁).symm.trans
        (heq.trans (Classical.choose_spec h0)))).2
    have heq : g (0, ht.choose_spec.choose) = g (0, a') :=
      hga₁.trans ((Prod.ext (rfl : s = s) hb_eq).trans hga'.symm)
    exact Prod.ext rfl (Prod.ext_iff.mp (hg heq)).2
  · exact absurd ⟨b, a', h0, hch, hga'⟩ ht

private lemma shortCardSwap_fixed {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} (hs : s ≠ 0) {a : A}
    (hnot : ¬ ∃ (b : B) (a' : A),
      ∃ h0 : hasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b)) :
    shortCardSwap g (s, a) = (s, a) := by
  unfold shortCardSwap
  dsimp only
  split_ifs
  · exact absurd ‹s = 0› hs
  · exact absurd ‹s = 0› hs
  · rfl

private lemma shortCardSwap_involutive {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    (hinv : ∀ i b, hasSpadeAt g i b → hasSpadeAt g 0 b) :
    Involutive (shortCardSwap g) := by
  classical
  rintro ⟨s, a⟩
  by_cases hs : s = 0
  · subst hs
    by_cases hne : (g (0, a)).1 = 0
    · rw [shortCardSwap_good g hne, shortCardSwap_good g hne]
    · set b := (g (0, a)).2
      set i := (g (0, a)).1
      have hga : g (0, a) = (i, b) := Prod.ext rfl rfl
      have h0 : hasSpadeAt g 0 (g (0, a)).2 := hinv i b ⟨a, hga⟩
      rw [shortCardSwap_bad g h0 hne]
      exact shortCardSwap_target hg hne h0 rfl hga
  · by_cases ht : ∃ (b : B) (a' : A),
        ∃ h0 : hasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b)
    · obtain ⟨b, a', h0, hch, hga'⟩ := ht
      rw [shortCardSwap_target hg hs h0 hch hga']
      have hne' : (g (0, a')).1 ≠ 0 := by rw [hga']; exact hs
      have h0' : hasSpadeAt g 0 (g (0, a')).2 := by rw [hga']; exact h0
      rw [shortCardSwap_bad g h0' hne']
      have hi' : (g (0, a')).1 = s := by rw [hga']
      have ha_eq : Classical.choose h0' = a := by
        have heq : g (0, Classical.choose h0') = g (0, a) := by
          rw [Classical.choose_spec h0', hga', ← hch, Classical.choose_spec h0]
        exact (Prod.ext_iff.mp (hg heq)).2
      exact Prod.ext hi' ha_eq
    · rw [shortCardSwap_fixed g hs ht, shortCardSwap_fixed g hs ht]

private noncomputable def shortShipOut {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  g ∘ shortCardSwap g

private lemma shortShipOut_injective {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    (hinv : ∀ i b, hasSpadeAt g i b → hasSpadeAt g 0 b) :
    Injective (shortShipOut g) :=
  hg.comp (shortCardSwap_involutive hg hinv).injective

private noncomputable def shortSeq {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ → Fin (n + 1) × A → Fin (n + 1) × B
  | 0 => f
  | k + 1 => shortShipOut (shortShapeUp (shortSeq f k))

private lemma shortSeq_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) (k : ℕ) :
    Injective (shortSeq f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact shortShipOut_injective (shortShapeUp_injective ih)
      (shortShapeUp_inv (shortSeq f k))

private lemma shortSeq_good_stable {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B}
    {k : ℕ} {a : A} {b : B} (hk : shortSeq f k (0, a) = (0, b)) :
    shortSeq f (k + 1) (0, a) = (0, b) := by
  have hgk : shortShapeUp (shortSeq f k) (0, a) = (0, b) :=
    shortShapeUp_eq_of_hasSpadeAt_zero (shortSeq f k) hk ⟨a, hk⟩
  have hz : (shortShapeUp (shortSeq f k) (0, a)).1 = 0 := by rw [hgk]
  rw [shortSeq.eq_2, shortShipOut, Function.comp_apply,
    shortCardSwap_good (shortShapeUp (shortSeq f k)) hz, hgk]

private lemma shortSeq_good_le {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B}
    {k m : ℕ} (hkm : k ≤ m) {a : A} {b : B} (hk : shortSeq f k (0, a) = (0, b)) :
    shortSeq f m (0, a) = (0, b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hk
  | succ d ih => exact shortSeq_good_stable (ih (Nat.le_add_right k d))

private lemma shortSeq_bad_step_locks {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {a : A} (hbad : ∀ m : ℕ, (shortSeq f m (0, a)).1 ≠ 0) (k : ℕ) :
    ∃ (b : B) (a_good : A),
      (shortSeq f k (0, a)).2 = b ∧
      shortSeq f (k + 1) (0, a_good) = (0, b) ∧
      shortSeq f (k + 1) ((shortSeq f k (0, a)).1, a_good) = shortSeq f k (0, a) := by
  classical
  set i := (shortSeq f k (0, a)).1
  set b := (shortSeq f k (0, a)).2
  have hfk_eq : shortSeq f k (0, a) = (i, b) := Prod.ext rfl rfl
  have hi : i ≠ 0 := hbad k
  have hgk_eq : shortShapeUp (shortSeq f k) (0, a) = (i, b) := by
    by_cases h0 : hasSpadeAt (shortSeq f k) 0 b
    · exact shortShapeUp_eq_of_hasSpadeAt_zero (shortSeq f k) hfk_eq h0
    · have hex : ∃ j : Fin (n + 1), hasSpadeAt (shortSeq f k) j b := ⟨i, a, hfk_eq⟩
      set i₀ := leftmostSpade (shortSeq f k) b hex
      by_cases hil : i = i₀
      · have hgk0 : shortShapeUp (shortSeq f k) (0, a) = (0, b) := by
          rw [shortShapeUp, Function.comp_apply, hfk_eq, hil,
            shortSpotSwap_leftmost_of_not (shortSeq f k) h0 hex]
        have hz : (shortShapeUp (shortSeq f k) (0, a)).1 = 0 := by rw [hgk0]
        have hnext : shortSeq f (k + 1) (0, a) = (0, b) := by
          rw [shortSeq.eq_2, shortShipOut, Function.comp_apply,
            shortCardSwap_good (shortShapeUp (shortSeq f k)) hz, hgk0]
        exact absurd (by rw [hnext] : (shortSeq f (k + 1) (0, a)).1 = 0) (hbad (k + 1))
      · have hsw : shortSpotSwap (shortSeq f k) (i, b) = (i, b) := by
          unfold shortSpotSwap
          dsimp only
          split_ifs with hc
          · rw [Equiv.swap_apply_of_ne_of_ne hi hil]
          · exact absurd ⟨h0, hex⟩ hc
        rw [shortShapeUp, Function.comp_apply, hfk_eq, hsw]
  have hsp0 : hasSpadeAt (shortShapeUp (shortSeq f k)) 0 b :=
    shortShapeUp_inv (shortSeq f k) i b ⟨a, hgk_eq⟩
  set a_good := Classical.choose hsp0
  have hag : shortShapeUp (shortSeq f k) (0, a_good) = (0, b) := Classical.choose_spec hsp0
  have hgk_inj := shortShapeUp_injective (shortSeq_injective hf k)
  refine ⟨b, a_good, rfl, ?_, ?_⟩
  · have hz : (shortShapeUp (shortSeq f k) (0, a_good)).1 = 0 := by rw [hag]
    rw [shortSeq.eq_2, shortShipOut, Function.comp_apply,
      shortCardSwap_good (shortShapeUp (shortSeq f k)) hz, hag]
  · rw [shortSeq.eq_2, shortShipOut, Function.comp_apply,
      shortCardSwap_target hgk_inj hi hsp0 rfl hgk_eq, hgk_eq, hfk_eq]

private lemma shortSeq_locked_forever {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {k : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) {a_good : A} {b : B}
    (hk_good : shortSeq f k (0, a_good) = (0, b))
    (hk_spot : shortSeq f k (i, a_good) = (i, b)) :
    ∀ m ≥ k, shortSeq f m (i, a_good) = (i, b) := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hk_spot
  | succ d ih =>
    have hkm : k ≤ k + d := Nat.le_add_right k d
    have hgood_m : shortSeq f (k + d) (0, a_good) = (0, b) :=
      shortSeq_good_le hkm hk_good
    have hspot_m : shortSeq f (k + d) (i, a_good) = (i, b) := ih hkm
    have hsp0 : hasSpadeAt (shortSeq f (k + d)) 0 b := ⟨a_good, hgood_m⟩
    have hgm_spot : shortShapeUp (shortSeq f (k + d)) (i, a_good) = (i, b) :=
      shortShapeUp_eq_of_hasSpadeAt_zero (shortSeq f (k + d)) hspot_m hsp0
    have hgm_good : shortShapeUp (shortSeq f (k + d)) (0, a_good) = (0, b) :=
      shortShapeUp_eq_of_hasSpadeAt_zero (shortSeq f (k + d)) hgood_m hsp0
    have hgm_inj := shortShapeUp_injective (shortSeq_injective hf (k + d))
    have hnot : ¬ ∃ (b' : B) (a' : A),
        ∃ h0' : hasSpadeAt (shortShapeUp (shortSeq f (k + d))) 0 b',
          Classical.choose h0' = a_good ∧
          shortShapeUp (shortSeq f (k + d)) (0, a') = (i, b') := by
      rintro ⟨b', a', h0', hch', hga'⟩
      have h0eq : ((0 : Fin (n + 1)), Classical.choose h0') = ((0 : Fin (n + 1)), a_good) :=
        Prod.ext rfl hch'
      have hb' : b' = b :=
        (Prod.ext_iff.mp ((Classical.choose_spec h0').symm.trans
          ((congrArg (shortShapeUp (shortSeq f (k + d))) h0eq).trans hgm_good))).2
      rw [hb', ← hgm_spot] at hga'
      exact hi (Prod.ext_iff.mp (hgm_inj hga')).1.symm
    change shortSeq f ((k + d) + 1) (i, a_good) = (i, b)
    rw [shortSeq.eq_2, shortShipOut, Function.comp_apply,
      shortCardSwap_fixed (shortShapeUp (shortSeq f (k + d))) hi hnot, hgm_spot]

private lemma shortSeq_bad_disjoint {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {a₁ a₂ : A} (ha₁ : ∀ m : ℕ, (shortSeq f m (0, a₁)).1 ≠ 0)
    (ha₂ : ∀ m : ℕ, (shortSeq f m (0, a₂)).1 ≠ 0)
    {k₁ k₂ : ℕ} (heq : shortSeq f k₁ (0, a₁) = shortSeq f k₂ (0, a₂)) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · obtain ⟨b, a_good, hb, hgood, hspot⟩ := shortSeq_bad_step_locks hf ha₁ k₁
    have hspot' : shortSeq f (k₁ + 1) ((shortSeq f k₁ (0, a₁)).1, a_good) =
        ((shortSeq f k₁ (0, a₁)).1, b) := hspot.trans (Prod.ext rfl hb)
    have hlock := shortSeq_locked_forever hf (ha₁ k₁) hgood hspot' k₂ (Nat.succ_le_of_lt hlt)
    have heq' : shortSeq f k₂ (0, a₂) = ((shortSeq f k₁ (0, a₁)).1, b) :=
      heq.symm.trans (Prod.ext rfl hb)
    have hinj := shortSeq_injective hf k₂ (hlock.trans heq'.symm)
    exact absurd (Prod.ext_iff.mp hinj).1 (ha₁ k₁)
  · exact ⟨(Prod.ext_iff.mp (shortSeq_injective hf k₁ heq)).2, rfl⟩
  · obtain ⟨b, a_good, hb, hgood, hspot⟩ := shortSeq_bad_step_locks hf ha₂ k₂
    have hspot' : shortSeq f (k₂ + 1) ((shortSeq f k₂ (0, a₂)).1, a_good) =
        ((shortSeq f k₂ (0, a₂)).1, b) := hspot.trans (Prod.ext rfl hb)
    have hlock := shortSeq_locked_forever hf (ha₂ k₂) hgood hspot' k₁ (Nat.succ_le_of_lt hgt)
    have heq' : shortSeq f k₁ (0, a₁) = ((shortSeq f k₂ (0, a₂)).1, b) :=
      heq.trans (Prod.ext rfl hb)
    have hinj := shortSeq_injective hf k₁ (hlock.trans heq'.symm)
    exact absurd (Prod.ext_iff.mp hinj).1 (ha₂ k₂)

private theorem fin_succ_mul_cancel {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    Nonempty (A ↪ B) := by
  classical
  cases n with
  | zero =>
    exact ⟨((finOneEquivSelf A).symm.toEmbedding.trans f).trans (finOneEquivSelf B).toEmbedding⟩
  | succ m =>
    let A_good : Set A := { a : A | ∃ k : ℕ, (shortSeq f k (0, a)).1 = 0 }
    let B_good : Set B := { b : B | ∃ k : ℕ, ∃ a : A, shortSeq f k (0, a) = (0, b) }
    have hex_good : ∀ a : A_good, ∃ b : B, ∃ k : ℕ, shortSeq f k (0, a.val) = (0, b) := by
      rintro ⟨a, k, hk⟩
      exact ⟨(shortSeq f k (0, a)).2, k, Prod.ext hk rfl⟩
    have hmem_B : ∀ a : A_good, Classical.choose (hex_good a) ∈ B_good := by
      intro a
      obtain ⟨k, hk⟩ := Classical.choose_spec (hex_good a)
      exact ⟨k, a.val, hk⟩
    let φ_good : A_good → B_good := fun a ↦ ⟨Classical.choose (hex_good a), hmem_B a⟩
    have hφ_inj : Injective φ_good := by
      rintro a₁ a₂ ha
      obtain ⟨k₁, hk₁⟩ := Classical.choose_spec (hex_good a₁)
      obtain ⟨k₂, hk₂⟩ := Classical.choose_spec (hex_good a₂)
      have hb : Classical.choose (hex_good a₁) = Classical.choose (hex_good a₂) :=
        Subtype.ext_iff.mp ha
      rw [hb] at hk₁
      let M := max k₁ k₂
      have hm₁ : shortSeq f M (0, a₁.val) = (0, Classical.choose (hex_good a₂)) :=
        shortSeq_good_le (le_max_left k₁ k₂) hk₁
      have hm₂ : shortSeq f M (0, a₂.val) = (0, Classical.choose (hex_good a₂)) :=
        shortSeq_good_le (le_max_right k₁ k₂) hk₂
      exact Subtype.ext
        (Prod.ext_iff.mp (shortSeq_injective f.injective M (hm₁.trans hm₂.symm))).2
    have hbad_rack : ∀ a : ↥A_goodᶜ, ∀ k : ℕ, (shortSeq f k (0, a.val)).2 ∈ B_good := by
      rintro ⟨a, ha⟩ k
      have hbad : ∀ k' : ℕ, (shortSeq f k' (0, a)).1 ≠ 0 := fun k' hk' ↦ ha ⟨k', hk'⟩
      obtain ⟨b, a_good, hb, hgood, _⟩ := shortSeq_bad_step_locks f.injective hbad k
      exact ⟨k + 1, a_good, hb ▸ hgood⟩
    let chain : ↥A_goodᶜ × ℕ ↪ { i : Fin (m + 2) // i ≠ 0 } × B_good :=
      ⟨fun (a, k) ↦
        (⟨(shortSeq f k (0, a.val)).1, fun hm ↦ a.property ⟨k, hm⟩⟩,
          ⟨(shortSeq f k (0, a.val)).2, hbad_rack a k⟩), by
        rintro ⟨⟨a₁, ha₁⟩, k₁⟩ ⟨⟨a₂, ha₂⟩, k₂⟩ hc
        have heq : shortSeq f k₁ (0, a₁) = shortSeq f k₂ (0, a₂) := by
          have h1 : (shortSeq f k₁ (0, a₁)).1 = (shortSeq f k₂ (0, a₂)).1 :=
            Subtype.ext_iff.mp (Prod.ext_iff.mp hc).1
          have h2 : (shortSeq f k₁ (0, a₁)).2 = (shortSeq f k₂ (0, a₂)).2 :=
            Subtype.ext_iff.mp (Prod.ext_iff.mp hc).2
          exact Prod.ext h1 h2
        obtain ⟨rfl, rfl⟩ := shortSeq_bad_disjoint f.injective
          (fun k' hk' ↦ ha₁ ⟨k', hk'⟩) (fun k' hk' ↦ ha₂ ⟨k', hk'⟩) heq
        rfl⟩
    have eSub : { i : Fin (m + 2) // i ≠ 0 } ≃ Fin (m + 1) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val - 1, by omega⟩
        invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩, Fin.ne_of_gt (Nat.succ_pos j.val)⟩
        left_inv := by
          rintro ⟨⟨k, hk⟩, hi⟩
          have hk0 : k ≠ 0 := fun h ↦ hi (Fin.ext h)
          exact Subtype.ext (Fin.ext (Nat.sub_add_cancel
            (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0))))
        right_inv := fun j ↦ Fin.ext rfl }
    have hsw_prod : Set.Swallows ↥A_goodᶜ (Fin (m + 1) × B_good) :=
      Set.swallows_iff_prod_nat.mpr
        ⟨chain.trans (Equiv.prodCongr eSub (Equiv.refl B_good)).toEmbedding⟩
    have hsw_B : Set.Swallows ↥A_goodᶜ B_good :=
      hsw_prod.of_fin_mul_right (Nat.succ_pos m)
    obtain ⟨f_sw⟩ := hsw_B
    let eA : A ≃ ↥A_goodᶜ ⊕ A_good :=
      (Equiv.Set.sumCompl A_good).symm.trans (Equiv.sumComm A_good ↥A_goodᶜ)
    let step1 : A ↪ ↥A_goodᶜ ⊕ B_good :=
      eA.toEmbedding.trans (Embedding.sumMap (Embedding.refl ↥A_goodᶜ) ⟨φ_good, hφ_inj⟩)
    let step2 : ↥A_goodᶜ ⊕ B_good ↪ B := f_sw.trans (Embedding.subtype (· ∈ B_good))
    exact ⟨step1.trans step2⟩

/-- **Choice-free finite division (embedding form)**: for $n \ge 1$,
$n \times A \hookrightarrow n \times B \implies A \hookrightarrow B$. -/
theorem Function.Embedding.fin_mul_cancel {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (h : Nonempty (Fin n × A ↪ Fin n × B)) :
    Nonempty (A ↪ B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨f⟩ := h
  exact fin_succ_mul_cancel f

/-- **Choice-free finite division (equivalence form)**: for $n \ge 1$,
$n \times A \simeq n \times B \implies A \simeq B$. -/
theorem Equiv.fin_mul_cancel {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (h : Nonempty (Fin n × A ≃ Fin n × B)) :
    Nonempty (A ≃ B) := by
  obtain ⟨e⟩ := h
  obtain ⟨f₁⟩ := Function.Embedding.fin_mul_cancel hn ⟨e.toEmbedding⟩
  obtain ⟨f₂⟩ := Function.Embedding.fin_mul_cancel hn ⟨e.symm.toEmbedding⟩
  exact Embedding.antisymm f₁ f₂

/-- **Conway--Doyle cancellation**: for $n \ge 1$, if $n \times A \hookrightarrow n \times B$ and
$B \hookrightarrow A$, then $A \hookrightarrow B$ and $A \simeq B$. -/
theorem Function.Embedding.conway_doyle_cancel {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (hAB : Nonempty (Fin n × A ↪ Fin n × B)) (hBA : Nonempty (B ↪ A)) :
    Nonempty (A ↪ B) ∧ Nonempty (A ≃ B) := by
  classical
  obtain ⟨f⟩ := hAB
  obtain ⟨g⟩ := hBA
  let C : Type u := ↥(Set.range g)ᶜ
  have eA : A ≃ B ⊕ C :=
    (Equiv.Set.sumCompl (Set.range g)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective g g.injective).symm (Equiv.refl C))
  have enA : (Fin n × A) ≃ (Fin n × B) ⊕ (Fin n × C) :=
    (Equiv.prodCongr (Equiv.refl (Fin n)) eA).trans (Equiv.prodSumDistrib (Fin n) B C)
  have hsw : Set.Swallows (Fin n × C) (Fin n × B) :=
    ⟨((Equiv.sumComm (Fin n × C) (Fin n × B)).toEmbedding.trans enA.symm.toEmbedding).trans f⟩
  have hCB : Set.Swallows C B := by
    have embC : C ↪ Fin n × C :=
      ⟨fun c ↦ (⟨0, hn⟩, c), fun c₁ c₂ hc ↦ (Prod.ext_iff.mp hc).2⟩
    exact (hsw.mono_left embC).of_fin_mul_right hn
  obtain ⟨f_sw⟩ := hCB
  have hAB' : Nonempty (A ↪ B) :=
    ⟨(eA.trans (Equiv.sumComm B C)).toEmbedding.trans f_sw⟩
  obtain ⟨fAB⟩ := hAB'
  exact ⟨⟨fAB⟩, Embedding.antisymm fAB g⟩

private theorem euclidean_division_coprime_step {m n : ℕ} {A B : Type u}
    (hm2 : 2 ≤ m) (hmn : m < n) (hcop : Nat.Coprime m n) (e : Fin m × A ≃ Fin n × B)
    (ih : ∀ {A' B' : Type u},
      Nat.Coprime m (n - m) → Nonempty (Fin m × A' ≃ Fin (n - m) × B') →
      ∃ R : Type u, Nonempty (A' ≃ Fin (n - m) × R) ∧ Nonempty (B' ≃ Fin m × R)) :
    ∃ R : Type u, Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R) := by
  classical
  have hm : 1 ≤ m := by omega
  have embB : Fin m × B ↪ Fin n × B :=
    ⟨fun (i, b) ↦ (⟨i.val, lt_trans i.isLt hmn⟩, b), fun (i₁, b₁) (i₂, b₂) h ↦ by
      obtain ⟨hi, hb⟩ := Prod.ext_iff.mp h
      exact Prod.ext (Fin.ext (Fin.mk.inj hi)) hb⟩
  have hmB_le_mA : Nonempty (Fin m × B ↪ Fin m × A) :=
    ⟨embB.trans e.symm.toEmbedding⟩
  obtain ⟨gBA⟩ := Function.Embedding.fin_mul_cancel hm hmB_le_mA
  let C : Type u := ↥(Set.range gBA)ᶜ
  have eA : A ≃ B ⊕ C :=
    (Equiv.Set.sumCompl (Set.range gBA)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective gBA gBA.injective).symm (Equiv.refl C))
  have emC_mB : Nonempty ((Fin m × C) ⊕ (Fin m × B) ≃ Fin n × B) := by
    refine ⟨((Equiv.sumComm (Fin m × C) (Fin m × B)).trans
      (Equiv.prodSumDistrib (Fin m) B C).symm).trans ?_⟩
    exact (Equiv.prodCongr (Equiv.refl (Fin m)) eA.symm).trans e
  obtain ⟨E, ⟨eCE⟩, _, hswEB⟩ := Equiv.add_mul_fin_remainder hmn emC_mB
  have hnm_pos : 1 ≤ n - m := by omega
  have hswE_nmB : Set.Swallows E (Fin (n - m) × B) :=
    hswEB.mono_right ⟨fun b ↦ (⟨0, hnm_pos⟩, b), fun b₁ b₂ hb ↦ (Prod.ext_iff.mp hb).2⟩
  obtain ⟨e_rem⟩ := (hswE_nmB.prod_fin (n := m - 1)).sum_equiv
  have hm_split : m = 1 + (m - 1) := by omega
  have e_mE : (Fin m × E) ≃ E ⊕ (Fin (m - 1) × E) := by
    conv_lhs => rw [hm_split]
    exact (finAddEquivSum 1 (m - 1) E).trans
      (Equiv.sumCongr (finOneEquivSelf E) (Equiv.refl (Fin (m - 1) × E)))
  have emCE_nmB : Fin m × (C ⊕ E) ≃ Fin (n - m) × B := by
    refine (Equiv.prodSumDistrib (Fin m) C E).trans ?_
    refine (Equiv.sumCongr (Equiv.refl (Fin m × C)) e_mE).trans ?_
    refine (Equiv.sumAssoc (Fin m × C) E (Fin (m - 1) × E)).symm.trans ?_
    refine (Equiv.sumCongr eCE (Equiv.refl (Fin (m - 1) × E))).trans ?_
    exact (Equiv.sumComm (Fin (n - m) × B) (Fin (m - 1) × E)).trans e_rem
  have hcop' : Nat.Coprime m (n - m) :=
    (Nat.coprime_sub_self_right (le_of_lt hmn)).mpr hcop
  obtain ⟨R, ⟨eR_CE⟩, ⟨eR_B⟩⟩ := ih hcop' ⟨emCE_nmB⟩
  obtain ⟨eEA⟩ := (hswEB.mono_right gBA).sum_equiv
  have hn_split : n = m + (n - m) := by omega
  have eA_nR : A ≃ Fin n × R := by
    refine eEA.symm.trans ((Equiv.sumComm E A).trans ?_)
    refine (Equiv.sumCongr eA (Equiv.refl E)).trans ?_
    refine (Equiv.sumAssoc B C E).trans ?_
    refine (Equiv.sumCongr eR_B eR_CE).trans ?_
    conv_rhs => rw [hn_split]
    exact (finAddEquivSum m (n - m) R).symm
  exact ⟨R, ⟨eA_nR⟩, ⟨eR_B⟩⟩

private theorem euclidean_division_coprime_same :
    ∀ (s m n : ℕ) {A B : Type u},
      m + n = s → Nat.Coprime m n →
      Nonempty (Fin m × A ≃ Fin n × B) →
      ∃ R : Type u, Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R)
  | s, m, n, A, B, hsum, hcop, ⟨e⟩ => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn1
      have eB : B ≃ Empty :=
        (finOneEquivSelf B).symm.trans (e.symm.trans (finZeroEquivEmpty A))
      exact ⟨A, ⟨(finOneEquivSelf A).symm⟩, ⟨eB.trans (finZeroEquivEmpty A).symm⟩⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
        subst hm1
        have eA : A ≃ Empty :=
          (finOneEquivSelf A).symm.trans (e.trans (finZeroEquivEmpty B))
        exact ⟨B, ⟨eA.trans (finZeroEquivEmpty B).symm⟩, ⟨(finOneEquivSelf B).symm⟩⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
        · exact ⟨B, ⟨(finOneEquivSelf A).symm.trans e⟩, ⟨(finOneEquivSelf B).symm⟩⟩
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
          · exact ⟨A, ⟨(finOneEquivSelf A).symm⟩, ⟨(finOneEquivSelf B).symm.trans e.symm⟩⟩
          · rcases lt_trichotomy m n with hmn | rfl | hnm
            · exact euclidean_division_coprime_step hm2 hmn hcop e fun hcop' he' ↦
                euclidean_division_coprime_same (s - m) m (n - m) (by omega) hcop' he'
            · have hm1 : m = 1 := (Nat.coprime_self m).mp hcop
              omega
            · obtain ⟨R, ⟨eB⟩, ⟨eA⟩⟩ :=
                euclidean_division_coprime_step hn2 hnm hcop.symm e.symm fun hcop' he' ↦
                  euclidean_division_coprime_same (s - n) n (m - n) (by omega) hcop' he'
              exact ⟨R, ⟨eA⟩, ⟨eB⟩⟩

/-- **Tarski--Lindenbaum Euclidean division (coprime case)**: if $m \times A \simeq n \times B$
with $\gcd(m, n) = 1$, there exists $R$ such that $A \simeq n \times R$ and
$B \simeq m \times R$. -/
theorem Equiv.euclidean_division_coprime {m n : ℕ} {A : Type u} {B : Type v}
    (hcop : Nat.Coprime m n) (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ R : Type (max u v), Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R) := by
  obtain ⟨e⟩ := h
  have e' : Fin m × ULift.{v, u} A ≃ Fin n × ULift.{u, v} B :=
    (Equiv.prodCongr (Equiv.refl (Fin m)) Equiv.ulift).trans
      (e.trans (Equiv.prodCongr (Equiv.refl (Fin n)) Equiv.ulift.symm))
  obtain ⟨R, ⟨eA⟩, ⟨eB⟩⟩ := euclidean_division_coprime_same (m + n) m n rfl hcop ⟨e'⟩
  exact ⟨R, ⟨Equiv.ulift.symm.trans eA⟩, ⟨Equiv.ulift.symm.trans eB⟩⟩

private def finMulEquivProd (d q : ℕ) (C : Type u) :
    (Fin (d * q) × C) ≃ (Fin d × (Fin q × C)) :=
  (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl C)).trans
    (Equiv.prodAssoc (Fin d) (Fin q) C)

/-- **Tarski--Lindenbaum Euclidean division (general case)**: if $m \times A \simeq n \times B$
with $d = \gcd(m, n) \ge 1$, there exists $R$ such that $A \simeq (n / d) \times R$ and
$B \simeq (m / d) \times R$. -/
theorem Equiv.euclidean_division {m n : ℕ} {A : Type u} {B : Type v}
    (hd : 0 < Nat.gcd m n) (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ R : Type (max u v),
      Nonempty (A ≃ Fin (n / Nat.gcd m n) × R) ∧
      Nonempty (B ≃ Fin (m / Nat.gcd m n) × R) := by
  obtain ⟨e⟩ := h
  set d := Nat.gcd m n
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have ed : Nonempty (Fin d × (Fin (m / d) × A) ≃ Fin d × (Fin (n / d) × B)) := by
    refine ⟨(finMulEquivProd d (m / d) A).symm.trans ?_⟩
    refine (Equiv.prodCongr (Equiv.cast (congrArg Fin hm_eq.symm)) (Equiv.refl A)).trans ?_
    refine e.trans ?_
    refine (Equiv.prodCongr (Equiv.cast (congrArg Fin hn_eq)) (Equiv.refl B)).trans ?_
    exact finMulEquivProd d (n / d) B
  obtain ⟨e'⟩ := Equiv.fin_mul_cancel hd ed
  exact Equiv.euclidean_division_coprime (Nat.coprime_div_gcd_div_gcd hd) ⟨e'⟩

end FiniteDivision

/-! ### 4. Cardinal Arithmetic Corollaries -/

namespace Cardinal

/-- For $n \ge 1$, $(n : \mathrm{Cardinal}) \cdot \#A \le (n : \mathrm{Cardinal}) \cdot \#B$
implies $\#A \le \#B$. -/
theorem mul_nat_cancel_le {n : ℕ} (hn : 1 ≤ n) {A B : Type u}
    (h : (n : Cardinal.{u}) * #A ≤ (n : Cardinal.{u}) * #B) :
    #A ≤ #B := by
  have h1 : #(Fin n × A) ≤ #(Fin n × B) := by simpa using h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h1
  obtain ⟨g⟩ := Function.Embedding.fin_mul_cancel hn ⟨f⟩
  exact (Cardinal.le_def _ _).mpr ⟨g⟩

/-- For $n \ge 1$, $(n : \mathrm{Cardinal}) \cdot \#A = (n : \mathrm{Cardinal}) \cdot \#B$
implies $\#A = \#B$. -/
theorem mul_nat_cancel {n : ℕ} (hn : 1 ≤ n) {A B : Type u}
    (h : (n : Cardinal.{u}) * #A = (n : Cardinal.{u}) * #B) :
    #A = #B :=
  le_antisymm (mul_nat_cancel_le hn h.le) (mul_nat_cancel_le hn h.ge)

end Cardinal
