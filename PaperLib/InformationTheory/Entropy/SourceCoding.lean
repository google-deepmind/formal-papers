module

public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.InformationTheory.Coding.Kraft

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kraft Tree Allocation, Optimal Prefix-Free Codes, and Shannon's Source Coding Bounds

Injective prefix-free and uniquely decodable source codes on finite alphabets, the converse Kraft
tree-allocation theorem realizing any length profile $\ell : X \to \mathbb{N}$ satisfying
$\sum_{x \in X} D^{-\ell(x)} \le 1$, base-$D$ discrete Shannon entropy, expected codeword
length, Shannon ceiling lengths, support restriction `PMF.restrictSupport`, finite indexed product
laws `PMF.pi`, and Shannon's non-asymptotic and block-coding source coding bounds.

## Main declarations

- `PMF.restrictSupport`, `PMF.pi`, `InformationTheory.IsPrefixFreeCode`,
  `InformationTheory.IsUniquelyDecodableCode`,
  `InformationTheory.exists_isPrefixFreeCode_of_sum_le_one`.
- `InformationTheory.pmfEntropyBase`, `InformationTheory.expectedCodeLength`,
  `InformationTheory.shannonCodeLength`, `InformationTheory.pmfEntropyBase_le_expectedCodeLength`,
  `InformationTheory.expectedCodeLength_eq_pmfEntropyBase_iff`.
- `InformationTheory.exists_isPrefixFreeCode_shannon_bounds`,
  `InformationTheory.exists_isPrefixFreeCode_restrictSupport_shannon_bounds`,
  `InformationTheory.pmfEntropyBase_pi`, `InformationTheory.pmfEntropyBase_pi_const`,
  `InformationTheory.exists_isPrefixFreeCode_blockRate_bounds`.

## References

* Shivkumar K. Manickam, *Probability Mass Functions for which Sources have the Maximum Minimum
  Expected Length*, arXiv:1903.03755 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace PMF

section SupportAndPi

variable {X : Type*}

/-- Restriction of `p : PMF X` to its support `p.support`. -/
def restrictSupport (p : PMF X) : PMF p.support :=
  ⟨fun x ↦ p x.val, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_subtype p.support p]
    have hind : p.support.indicator p = p := Set.indicator_support
    rw [hind, p.tsum_coe]⟩

/-- Definitional unfolding of `PMF.restrictSupport`. -/
lemma restrictSupport_def (p : PMF X) : (p.restrictSupport : p.support → ℝ≥0∞) = fun x ↦ p x.val :=
  rfl

/-- Pointwise evaluation of `p.restrictSupport` on `p.support`. -/
@[simp, grind =] lemma restrictSupport_apply (p : PMF X) (x : p.support) :
    p.restrictSupport x = p x.val := rfl

/-- Every element of `p.support` has strictly nonzero mass under `p.restrictSupport`. -/
lemma restrictSupport_apply_ne_zero (p : PMF X) (x : p.support) : p.restrictSupport x ≠ 0 :=
  (p.mem_support_iff x.val).mp x.property

/-- `p.restrictSupport` has full support `Set.univ` on `p.support`. -/
@[simp] lemma support_restrictSupport (p : PMF X) : p.restrictSupport.support = Set.univ := by
  ext x; simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  exact p.restrictSupport_apply_ne_zero x

universe u v in
/-- Independent product probability mass function on `∀ i, α i` with mass `∏ i, p i (f i)`. -/
def pi {ι : Type u} [Fintype ι] {α : ι → Type v} (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun f ↦ ∏ i, p i (f i), CompleteLattice.summable.hasSum_iff.2 <| by
    have hfin : ∀ (n : ℕ) {β : Fin n → Type v} (q : ∀ i, PMF (β i)),
        ∑' f : ∀ i, β i, ∏ i, q i (f i) = 1 := by
      intro n; induction n with
      | zero => intro β q; rw [tsum_fintype]; simp
      | succ n ih =>
        intro β q; rw [← (Fin.consEquiv β).tsum_eq, _root_.tsum_prod']
        have hprod : ∀ (x : β 0) (g : ∀ j : Fin n, β j.succ),
            (∏ i : Fin (n + 1), q i (Fin.consEquiv β (x, g) i)) =
              q 0 x * ∏ j : Fin n, q j.succ (g j) := fun _ _ ↦ Fin.prod_univ_succ _
        simp_rw [hprod, ENNReal.tsum_mul_left, ih fun j ↦ q j.succ, mul_one, (q 0).tsum_coe]
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let ev : (∀ j : Fin (Fintype.card ι), α (e j)) ≃ ∀ i : ι, α i := Equiv.piCongrLeft α e
    rw [← ev.tsum_eq]
    have hcongr : ∀ g : ∀ j, α (e j), (∏ i, p i (ev g i)) = ∏ j, p (e j) (g j) := fun g ↦
      (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ ↦ by simp [ev])
    simp_rw [hcongr]
    exact hfin (Fintype.card ι) fun j ↦ p (e j)⟩

/-- Definitional unfolding of `PMF.pi`. -/
lemma pi_def {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ i, PMF (α i)) :
    (PMF.pi p : (∀ i, α i) → ℝ≥0∞) = fun f ↦ ∏ i, p i (f i) := rfl

/-- Pointwise evaluation of `PMF.pi p` at a tuple `f`. -/
@[simp, grind =] lemma pi_apply {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i) : PMF.pi p f = ∏ i, p i (f i) := rfl

/-- The support of `PMF.pi p` is the Cartesian product of the coordinate supports. -/
@[simp] lemma support_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ i, PMF (α i)) :
    (PMF.pi p).support = Set.pi Set.univ fun i ↦ (p i).support := by
  ext f; simp [PMF.mem_support_iff, Finset.prod_eq_zero_iff]

/-- If each factor `p i` has full support, `PMF.pi p` has full support. -/
lemma pi_apply_ne_zero {ι : Type*} [Fintype ι] {α : ι → Type*} {p : ∀ i, PMF (α i)}
    (hp : ∀ i x, p i x ≠ 0) (f : ∀ i, α i) : PMF.pi p f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i (f i)

end SupportAndPi

end PMF

namespace InformationTheory

/-! ### Injective prefix-free and uniquely decodable source codes -/

section CodePredicates

variable {X Y A : Type*}

/-- An injective prefix-free source code `c : X → List A`: `c` is injective and `Set.range c` is
prefix-free. -/
def IsPrefixFreeCode (c : X → List A) : Prop :=
  Function.Injective c ∧ IsPrefixFree (Set.range c)

/-- Definitional unfolding of `IsPrefixFreeCode`. -/
lemma isPrefixFreeCode_def (c : X → List A) :
    IsPrefixFreeCode c = (Function.Injective c ∧ IsPrefixFree (Set.range c)) := rfl

/-- Equivalence characterization of `IsPrefixFreeCode`. -/
@[simp, grind =] lemma isPrefixFreeCode_iff {c : X → List A} :
    IsPrefixFreeCode c ↔ Function.Injective c ∧ IsPrefixFree (Set.range c) := Iff.rfl

/-- An injective uniquely decodable source code `c : X → List A`: `c` is injective and
`Set.range c` is uniquely decodable. -/
def IsUniquelyDecodableCode (c : X → List A) : Prop :=
  Function.Injective c ∧ IsUniquelyDecodable (Set.range c)

/-- Definitional unfolding of `IsUniquelyDecodableCode`. -/
lemma isUniquelyDecodableCode_def (c : X → List A) :
    IsUniquelyDecodableCode c = (Function.Injective c ∧ IsUniquelyDecodable (Set.range c)) := rfl

/-- Equivalence characterization of `IsUniquelyDecodableCode`. -/
@[simp, grind =] lemma isUniquelyDecodableCode_iff {c : X → List A} :
    IsUniquelyDecodableCode c ↔ Function.Injective c ∧ IsUniquelyDecodable (Set.range c) :=
  Iff.rfl

/-- Characterizes `IsPrefixFreeCode c` directly on source symbols: `c x₁ <+: c x₂ → x₁ = x₂`. -/
theorem isPrefixFreeCode_iff_forall_prefix {c : X → List A} :
    IsPrefixFreeCode c ↔ ∀ x₁ x₂ : X, c x₁ <+: c x₂ → x₁ = x₂ := by
  refine ⟨fun ⟨hinj, hpf⟩ x₁ x₂ hpref ↦ hinj (hpf (c x₁) ⟨x₁, rfl⟩ (c x₂) ⟨x₂, rfl⟩ hpref),
    fun h ↦ ⟨fun x₁ x₂ heq ↦ h x₁ x₂ (heq ▸ List.prefix_refl _), ?_⟩⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hpref
  rw [h x₁ x₂ hpref]

/-- Every prefix-free source code `c` is injective. -/
lemma IsPrefixFreeCode.injective {c : X → List A} (hc : IsPrefixFreeCode c) :
    Function.Injective c := hc.1

/-- The codeword image `Set.range c` of a prefix-free source code is prefix-free. -/
lemma IsPrefixFreeCode.isPrefixFree_range {c : X → List A} (hc : IsPrefixFreeCode c) :
    IsPrefixFree (Set.range c) := hc.2

/-- Every uniquely decodable source code `c` is injective. -/
lemma IsUniquelyDecodableCode.injective {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    Function.Injective c := hc.1

/-- The codeword image `Set.range c` of a uniquely decodable source code is uniquely decodable. -/
lemma IsUniquelyDecodableCode.isUniquelyDecodable_range {c : X → List A}
    (hc : IsUniquelyDecodableCode c) : IsUniquelyDecodable (Set.range c) := hc.2

/-- Every codeword of a uniquely decodable source code is nonempty. -/
lemma IsUniquelyDecodableCode.ne_nil {c : X → List A} (hc : IsUniquelyDecodableCode c) (x : X) :
    c x ≠ [] := fun h ↦ hc.2.epsilon_notMem ⟨x, h⟩

/-- On `[Nontrivial X]`, every injective prefix-free code has no empty codeword. -/
theorem IsPrefixFreeCode.ne_nil [Nontrivial X] {c : X → List A} (hc : IsPrefixFreeCode c)
    (x : X) : c x ≠ [] := fun hnil ↦ by
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy ((isPrefixFreeCode_iff_forall_prefix.mp hc x y (hnil ▸ List.nil_prefix)).symm)

/-- On `[Nontrivial X]`, every injective prefix-free code is uniquely decodable. -/
theorem IsPrefixFreeCode.isUniquelyDecodableCode [Nontrivial X] {c : X → List A}
    (hc : IsPrefixFreeCode c) : IsUniquelyDecodableCode c := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨hc.1, hc.2.isUniquelyDecodable_of_nontrivial
    ⟨c x₁, ⟨x₁, rfl⟩, c x₂, ⟨x₂, rfl⟩, hc.1.ne hne⟩⟩

/-- Precomposing an injective prefix-free code with an equivalence preserves `IsPrefixFreeCode`. -/
lemma IsPrefixFreeCode.comp_equiv {c : X → List A} (hc : IsPrefixFreeCode c) (e : Y ≃ X) :
    IsPrefixFreeCode (c ∘ e) :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun y₁ y₂ hpref ↦
    e.injective (isPrefixFreeCode_iff_forall_prefix.mp hc (e y₁) (e y₂) hpref)

/-- Kraft–McMillan sum bound reindexed along an injective uniquely decodable source code:
$\sum_{x \in X} |A|^{-|c(x)|} \le 1$. -/
theorem IsUniquelyDecodableCode.sum_one_div_card_pow_length_le_one [Fintype X] [Fintype A]
    [Nonempty A] {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length ≤ 1 := by
  classical
  let S : Finset (List A) := Finset.univ.image c
  have hcoe : (S : Set (List A)) = Set.range c := by simp [S]
  have hud : IsUniquelyDecodable (S : Set (List A)) := hcoe ▸ hc.2
  have hsum : ∑ w ∈ S, (1 / (Fintype.card A : ℝ)) ^ w.length =
      ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length :=
    Finset.sum_image (f := fun w : List A ↦ (1 / (Fintype.card A : ℝ)) ^ w.length)
      fun _ _ _ _ heq ↦ hc.1 heq
  exact hsum.symm.trans_le hud.finsetSum_one_div_card_pow_length_le_one

/-- Kraft sum bound reindexed along an injective prefix-free source code:
$\sum_{x \in X} |A|^{-|c(x)|} \le 1$. -/
theorem IsPrefixFreeCode.sum_one_div_card_pow_length_le_one [Fintype X] [Fintype A] [Nonempty A]
    {c : X → List A} (hc : IsPrefixFreeCode c) :
    ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length ≤ 1 := by
  classical
  let S : Finset (List A) := Finset.univ.image c
  have hcoe : (S : Set (List A)) = Set.range c := by simp [S]
  have hpf : IsPrefixFree (S : Set (List A)) := hcoe ▸ hc.2
  have hsum : ∑ w ∈ S, (1 / (Fintype.card A : ℝ)) ^ w.length =
      ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length :=
    Finset.sum_image (f := fun w : List A ↦ (1 / (Fintype.card A : ℝ)) ^ w.length)
      fun _ _ _ _ heq ↦ hc.1 heq
  exact hsum.symm.trans_le hpf.finsetSum_one_div_card_pow_length_le_one

end CodePredicates
/-! ### Converse Kraft theorem for prefix-free tree codes -/

section KraftConverse

private def wordOfNat (D : ℕ) (hD : 0 < D) : ℕ → ℕ → List (Fin D)
  | 0, _ => []
  | L + 1, n => wordOfNat D hD L (n / D) ++ [⟨n % D, Nat.mod_lt n hD⟩]

private lemma wordOfNat_length (D : ℕ) (hD : 0 < D) (L n : ℕ) :
    (wordOfNat D hD L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [wordOfNat, ih]

private lemma wordOfNat_eq_iff (D : ℕ) (hD : 0 < D) :
    ∀ {L n₁ n₂ : ℕ}, n₁ < D ^ L → n₂ < D ^ L →
      (wordOfNat D hD L n₁ = wordOfNat D hD L n₂ ↔ n₁ = n₂)
  | 0, n₁, n₂, hn₁, hn₂ => by
    simp only [pow_zero, Nat.lt_one_iff] at hn₁ hn₂; subst hn₁; subst hn₂; simp [wordOfNat]
  | L + 1, n₁, n₂, hn₁, hn₂ => by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hd₁ : n₁ / D < D ^ L := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn₁)
    have hd₂ : n₂ / D < D ^ L := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn₂)
    obtain ⟨hpref, hlast⟩ := List.append_inj h (by simp [wordOfNat_length])
    have hq : n₁ / D = n₂ / D := (wordOfNat_eq_iff D hD hd₁ hd₂).mp hpref
    have hr : n₁ % D = n₂ % D := by simpa using hlast
    have h1 := Nat.div_add_mod n₁ D; have h2 := Nat.div_add_mod n₂ D
    have hq' : D * (n₁ / D) = D * (n₂ / D) := congrArg (D * ·) hq
    omega

private lemma wordOfNat_prefix_add (D : ℕ) (hD : 0 < D) (L : ℕ) :
    ∀ (k n : ℕ), wordOfNat D hD L (n / D ^ k) <+: wordOfNat D hD (L + k) n
  | 0, _ => by simp
  | k + 1, n => by
    have h1 : wordOfNat D hD L (n / D ^ (k + 1)) <+: wordOfNat D hD (L + k) (n / D) := by
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using wordOfNat_prefix_add D hD L k (n / D)
    exact h1.trans ⟨[⟨n % D, Nat.mod_lt n hD⟩], rfl⟩

private lemma wordOfNat_prefix_iff (D : ℕ) (hD : 0 < D) {L₁ L₂ n₁ n₂ : ℕ}
    (hn₁ : n₁ < D ^ L₁) (hn₂ : n₂ < D ^ L₂) :
    wordOfNat D hD L₁ n₁ <+: wordOfNat D hD L₂ n₂ ↔ L₁ ≤ L₂ ∧ n₂ / D ^ (L₂ - L₁) = n₁ := by
  constructor
  · intro hp
    have hle : L₁ ≤ L₂ := by simpa [wordOfNat_length] using hp.length_le
    have hp2 : wordOfNat D hD L₁ (n₂ / D ^ (L₂ - L₁)) <+: wordOfNat D hD L₂ n₂ := by
      simpa [Nat.add_sub_of_le hle] using wordOfNat_prefix_add D hD L₁ (L₂ - L₁) n₂
    rcases hp with ⟨t₁, ht₁⟩; rcases hp2 with ⟨t₂, ht₂⟩
    have heq_words := (List.append_inj (ht₂.trans ht₁.symm) (by simp [wordOfNat_length])).1
    have hlt_div : n₂ / D ^ (L₂ - L₁) < D ^ L₁ :=
      Nat.div_lt_of_lt_mul (by simpa [← pow_add, Nat.sub_add_cancel hle] using hn₂)
    exact ⟨hle, (wordOfNat_eq_iff D hD hlt_div hn₁).mp heq_words⟩
  · rintro ⟨hle, rfl⟩
    simpa [Nat.add_sub_of_le hle] using wordOfNat_prefix_add D hD L₁ (L₂ - L₁) n₂

/-- **Converse Kraft theorem for prefix-free tree codes**: for any finite source alphabet `X`, any
finite nonempty code alphabet `A`, and any codeword length profile `ℓ : X → ℕ` satisfying Kraft's
inequality $\sum_{x \in X} |A|^{-\ell(x)} \le 1$, there exists an injective prefix-free code
`c : X → List A` with `(c x).length = ℓ x` for every `x : X`. -/
theorem exists_isPrefixFreeCode_of_sum_le_one {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    (ℓ : X → ℕ) (hKraft : ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) :
    ∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x := by
  classical
  let D := Fintype.card A; have hD : 0 < D := Fintype.card_pos
  let m := Fintype.card X
  let eX : X ≃ Fin m := Fintype.equivFin X
  let eA : Fin D ≃ A := (Fintype.equivFin A).symm
  let f₀ : Fin m → ℕ := fun i ↦ ℓ (eX.symm i)
  let σ : Equiv.Perm (Fin m) := Tuple.sort f₀
  let L : Fin m → ℕ := f₀ ∘ σ
  have hmono : Monotone L := Tuple.monotone_sort f₀
  let Lmax : ℕ := Finset.univ.sup L
  have hLmax : ∀ k : Fin m, L k ≤ Lmax := fun k ↦ Finset.le_sup (Finset.mem_univ k)
  have hsum_real : ∑ k : Fin m, (1 / (D : ℝ)) ^ L k ≤ 1 :=
    ((Equiv.sum_comp σ fun i ↦ (1 / (D : ℝ)) ^ f₀ i).trans
      (Equiv.sum_comp eX.symm fun x ↦ (1 / (D : ℝ)) ^ ℓ x)).trans_le hKraft
  have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsum_nat : ∑ k : Fin m, D ^ (Lmax - L k) ≤ D ^ Lmax := by
    have hmul := mul_le_mul_of_nonneg_left hsum_real (pow_nonneg hD_real.le Lmax)
    rw [mul_one, Finset.mul_sum] at hmul
    have hterm : ∀ k : Fin m,
        (D : ℝ) ^ Lmax * (1 / (D : ℝ)) ^ L k = ((D ^ (Lmax - L k) : ℕ) : ℝ) := fun k ↦ by
      rw [Nat.cast_pow, show Lmax = Lmax - L k + L k from (Nat.sub_add_cancel (hLmax k)).symm,
        pow_add, mul_assoc, ← mul_pow, mul_one_div_cancel hD_real.ne', one_pow, mul_one,
        Nat.add_sub_cancel]
    simp_rw [hterm] at hmul; exact_mod_cast hmul
  let N : Fin m → ℕ := fun k ↦ ∑ j ∈ Finset.Iio k, D ^ (L k - L j)
  have hN_scale : ∀ (k : Fin m) (M : ℕ), L k ≤ M →
      (N k + 1) * D ^ (M - L k) = ∑ j ∈ Finset.Iic k, D ^ (M - L j) := by
    intro k M hkM
    have hins : insert k (Finset.Iio k) = Finset.Iic k := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic, le_iff_eq_or_lt]
    rw [add_mul, one_mul, Finset.sum_mul, ← hins, Finset.sum_insert (by simp), add_comm]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : L j ≤ L k := hmono (Finset.mem_Iio.mp hj).le
    rw [← pow_add, show L k - L j + (M - L k) = M - L j by omega]
  have hN_lt : ∀ k : Fin m, N k < D ^ L k := fun k ↦ by
    have hle1 : (N k + 1) * D ^ (Lmax - L k) ≤ D ^ Lmax :=
      (hN_scale k Lmax (hLmax k)).trans_le <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hsum_nat
    have hle2 : (N k + 1) * D ^ (Lmax - L k) ≤ D ^ L k * D ^ (Lmax - L k) := by
      simpa [← pow_add, Nat.add_sub_of_le (hLmax k)] using hle1
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hle2 (pow_pos hD _))
  have hdisj : ∀ {a b : Fin m}, a < b → N b / D ^ (L b - L a) ≠ N a := fun {a b} hab heq ↦ by
    have hsub : Finset.Iic a ⊆ Finset.Iio b := fun j hj ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hj).trans_lt hab)
    have hle_Nb : (N a + 1) * D ^ (L b - L a) ≤ N b :=
      (hN_scale a (L b) (hmono hab.le)).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    have hdiv_ge := (Nat.le_div_iff_mul_le (pow_pos hD _)).mpr hle_Nb
    omega
  let cFin : Fin m → List (Fin D) := fun k ↦ wordOfNat D hD (L k) (N k)
  have hcFin_no_pref : ∀ a b : Fin m, cFin a <+: cFin b → a = b := fun a b hpref ↦ by
    obtain ⟨hLab, hdiv⟩ := (wordOfNat_prefix_iff D hD (hN_lt a) (hN_lt b)).mp hpref
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact False.elim (hdisj hab hdiv)
    · rfl
    · have hLeq : L a = L b := le_antisymm hLab (hmono hba.le)
      have hNba : N b = N a := by simpa [hLeq] using hdiv
      exact False.elim (hdisj hba (by simp [hLeq, hNba]))
  let c : X → List A := fun x ↦ (cFin (σ.symm (eX x))).map eA
  refine ⟨c, isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ ⟨t, ht⟩ ↦ ?_, fun x ↦ ?_⟩
  · have ht' : t = (t.map eA.symm).map eA := by simp [List.map_map]
    rw [ht', ← List.map_append] at ht
    exact eX.injective (σ.symm.injective
      (hcFin_no_pref _ _ ⟨t.map eA.symm, List.map_injective_iff.mpr eA.injective ht⟩))
  · simp [c, cFin, wordOfNat_length, L, f₀]

/-- Converse Kraft theorem on `[Nontrivial X]`: the prefix-free code is also uniquely decodable and
contains no empty word. -/
theorem exists_isPrefixFreeCode_and_isUniquelyDecodableCode_of_sum_le_one {X A : Type*}
    [Fintype X] [Nontrivial X] [Fintype A] [Nonempty A] (ℓ : X → ℕ)
    (hKraft : ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) :
    ∃ c : X → List A, IsPrefixFreeCode c ∧ IsUniquelyDecodableCode c ∧
      (∀ x : X, c x ≠ []) ∧ ∀ x : X, (c x).length = ℓ x := by
  obtain ⟨c, hpf, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one ℓ hKraft
  exact ⟨c, hpf, hpf.isUniquelyDecodableCode, hpf.ne_nil, hlen⟩

end KraftConverse
/-! ### Base-$D$ Shannon entropy, expected codeword length, and Shannon ceiling lengths -/

section Definitions

variable {X : Type*}

/-- Base-$D$ discrete Shannon entropy $H_D(p) = H_{\mathbb{R}}(p) / \log D$ on finite `X`. -/
def pmfEntropyBase [Fintype X] (D : ℕ) (p : PMF X) : ℝ :=
  (∑ x : X, Real.negMulLog (p x).toReal) / Real.log D

/-- Definitional unfolding of `pmfEntropyBase`. -/
lemma pmfEntropyBase_def [Fintype X] (D : ℕ) (p : PMF X) :
    pmfEntropyBase D p = (∑ x : X, Real.negMulLog (p x).toReal) / Real.log D := rfl

/-- Base-$D$ discrete Shannon entropy is nonnegative for every natural base `D` and `p : PMF X`. -/
theorem pmfEntropyBase_nonneg [Fintype X] (D : ℕ) (p : PMF X) : 0 ≤ pmfEntropyBase D p := by
  rw [pmfEntropyBase_def]
  have hsum : 0 ≤ ∑ x : X, Real.negMulLog (p x).toReal :=
    Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_nonneg hsum (Real.log_natCast_nonneg D)

/-- Base-`D` Shannon entropy of `PMF.pure a` vanishes. -/
@[simp, grind =] lemma pmfEntropyBase_pure [Fintype X] (D : ℕ) (a : X) :
    pmfEntropyBase D (PMF.pure a) = 0 := by
  classical
  rw [pmfEntropyBase_def, Finset.sum_eq_zero (fun x _ ↦ ?_), zero_div]
  by_cases h : x = a <;> simp [PMF.pure_apply, h]

/-- Bridge between `pmfShannonEntropy p` in $[0, \infty]$ and `pmfEntropyBase D p` for $D \ge 2$. -/
theorem pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    (p : PMF X) : pmfShannonEntropy p = ENNReal.ofReal (Real.log D * pmfEntropyBase D p) := by
  have hD_gt1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  rw [pmfShannonEntropy_fintype, pmfEntropyBase_def,
    mul_div_cancel₀ _ (Real.log_pos hD_gt1).ne']; rfl

/-- Expected codeword length $L(p, \ell) = \sum_{x \in X} p(x) \ell(x)$ under `p : PMF X`. -/
def expectedCodeLength [Fintype X] (p : PMF X) (ℓ : X → ℕ) : ℝ :=
  ∑ x : X, (p x).toReal * (ℓ x : ℝ)

/-- Definitional unfolding of `expectedCodeLength`. -/
lemma expectedCodeLength_def [Fintype X] (p : PMF X) (ℓ : X → ℕ) :
    expectedCodeLength p ℓ = ∑ x : X, (p x).toReal * (ℓ x : ℝ) := rfl

/-- Expected codeword length is nonnegative for every `p : PMF X` and `ℓ : X → ℕ`. -/
theorem expectedCodeLength_nonneg [Fintype X] (p : PMF X) (ℓ : X → ℕ) :
    0 ≤ expectedCodeLength p ℓ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Expected codeword length of a constant length profile `k` equals `k`. -/
@[simp] lemma expectedCodeLength_const [Fintype X] (p : PMF X) (k : ℕ) :
    expectedCodeLength p (fun _ ↦ k) = k := by
  rw [expectedCodeLength_def, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

/-- Expected codeword length under `PMF.pure a` evaluates `ℓ a`. -/
@[simp, grind =] lemma expectedCodeLength_pure [Fintype X] (a : X) (ℓ : X → ℕ) :
    expectedCodeLength (PMF.pure a) ℓ = ℓ a := by
  classical
  rw [expectedCodeLength_def, Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x _ hxa; simp [PMF.pure_apply, hxa]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Shannon ceiling codeword length $\ell_{\mathrm{Sh},D}(p, x) = \lceil -\log_D p(x) \rceil$
for $p(x) > 0$ (and $0$ at $p(x) = 0$). -/
def shannonCodeLength (D : ℕ) (p : PMF X) (x : X) : ℕ := by
  classical exact if p x = 0 then 0 else ⌈-Real.log (p x).toReal / Real.log D⌉₊

/-- Definitional unfolding of `shannonCodeLength`. -/
lemma shannonCodeLength_def (D : ℕ) (p : PMF X) (x : X) :
    shannonCodeLength D p x =
      by classical exact if p x = 0 then 0 else ⌈-Real.log (p x).toReal / Real.log D⌉₊ := rfl

/-- At zero-probability atoms `p x = 0`, `shannonCodeLength D p x = 0`. -/
@[simp] lemma shannonCodeLength_of_eq_zero (D : ℕ) {p : PMF X} {x : X} (hx : p x = 0) :
    shannonCodeLength D p x = 0 := by simp [shannonCodeLength, hx]

/-- At positive-probability atoms `p x ≠ 0`, `shannonCodeLength` is `⌈-log p(x) / log D⌉₊`. -/
lemma shannonCodeLength_of_ne_zero (D : ℕ) {p : PMF X} {x : X} (hx : p x ≠ 0) :
    shannonCodeLength D p x = ⌈-Real.log (p x).toReal / Real.log D⌉₊ := by
  simp [shannonCodeLength, hx]

/-- Every Shannon ceiling length of a point mass `PMF.pure a` vanishes. -/
@[simp, grind =] lemma shannonCodeLength_pure (D : ℕ) (a x : X) :
    shannonCodeLength D (PMF.pure a) x = 0 := by
  classical by_cases h : x = a <;> simp [shannonCodeLength, PMF.pure_apply, h]

end Definitions

/-! ### Shannon's noiseless source coding theorem: converse and ceiling code upper bounds -/

section SourceCodingBounds

variable {X A : Type*} [Fintype X]

private lemma expectedCodeLength_sub_pmfEntropyBase_mul_log {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    (ℓ : X → ℕ) :
    Real.log D * (expectedCodeLength p ℓ - pmfEntropyBase D p) =
      (∑ x : X, (1 / (D : ℝ)) ^ ℓ x *
          klFun ((p x).toReal / ((1 / (D : ℝ)) ^ ℓ x / ∑ y : X, (1 / (D : ℝ)) ^ ℓ y))) /
        (∑ y : X, (1 / (D : ℝ)) ^ ℓ y) -
      Real.log (∑ y : X, (1 / (D : ℝ)) ^ ℓ y) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  let w : X → ℝ := fun x ↦ (1 / (D : ℝ)) ^ ℓ x
  have hw_pos : ∀ x, 0 < w x := fun x ↦ pow_pos (one_div_pos.mpr hD_pos) (ℓ x)
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let Z : ℝ := ∑ y : X, w y
  have hZ_pos : 0 < Z :=
    (hw_pos x₀).trans_le (Finset.single_le_sum (fun y _ ↦ (hw_pos y).le) (Finset.mem_univ x₀))
  let q : X → ℝ := fun x ↦ w x / Z
  have hq_pos : ∀ x, 0 < q x := fun x ↦ div_pos (hw_pos x) hZ_pos
  have hq_sum : ∑ x : X, q x = 1 := by simp only [q, ← Finset.sum_div, Z, div_self hZ_pos.ne']
  have hterm : ∀ x : X, q x * klFun ((p x).toReal / q x) =
      (p x).toReal * ((ℓ x : ℝ) * Real.log D + Real.log Z) - Real.negMulLog (p x).toReal +
        q x - (p x).toReal := fun x ↦ by
    by_cases hpx : (p x).toReal = 0
    · simp [klFun_apply, hpx]
    · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
      have hlog_q : Real.log (q x) = -(ℓ x : ℝ) * Real.log D - Real.log Z := by
        rw [show q x = w x / Z from rfl, Real.log_div (hw_pos x).ne' hZ_pos.ne']
        simp only [w, Real.log_pow, one_div, Real.log_inv]; ring
      rw [klFun_apply, Real.negMulLog_def, Real.log_div hpx_pos.ne' (hq_pos x).ne', hlog_q]
      field_simp [(hq_pos x).ne']; ring
  have hsum_kl : ∑ x : X, q x * klFun ((p x).toReal / q x) =
      Real.log D * (expectedCodeLength p ℓ - pmfEntropyBase D p) + Real.log Z := by
    calc
      ∑ x : X, q x * klFun ((p x).toReal / q x)
        = ∑ x : X, ((p x).toReal * ((ℓ x : ℝ) * Real.log D + Real.log Z) -
            Real.negMulLog (p x).toReal + q x - (p x).toReal) :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = (∑ x : X, (p x).toReal * ((ℓ x : ℝ) * Real.log D)) +
            (∑ x : X, (p x).toReal) * Real.log Z - (∑ x : X, Real.negMulLog (p x).toReal) +
            (∑ x : X, q x) - (∑ x : X, (p x).toReal) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = Real.log D * (expectedCodeLength p ℓ - pmfEntropyBase D p) + Real.log Z := by
          rw [p.sum_toReal_eq_one, hq_sum, mul_sub, expectedCodeLength_def, pmfEntropyBase_def,
            mul_div_cancel₀ _ hlogD_pos.ne', Finset.mul_sum]
          have h1 : ∑ x : X, (p x).toReal * ((ℓ x : ℝ) * Real.log D) =
              ∑ x : X, Real.log D * ((p x).toReal * (ℓ x : ℝ)) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
          rw [h1]; ring
  have hsum_kl' : (∑ x : X, w x * klFun ((p x).toReal / q x)) / Z =
      ∑ x : X, q x * klFun ((p x).toReal / q x) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by simp only [q]; ring
  dsimp only [w, q, Z] at hsum_kl hsum_kl'; linarith

/-- **Shannon source coding converse lower bound**: for $D \ge 2$ and any `ℓ : X → ℕ` satisfying
$\sum_{x \in X} D^{-\ell(x)} \le 1$, one has $H_D(p) \le L(p, \ell)$. -/
theorem pmfEntropyBase_le_expectedCodeLength {D : ℕ} (hD : 2 ≤ D) (p : PMF X) {ℓ : X → ℕ}
    (hKraft : ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1) :
    pmfEntropyBase D p ≤ expectedCodeLength p ℓ := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let w : X → ℝ := fun x ↦ (1 / (D : ℝ)) ^ ℓ x
  have hw_pos : ∀ x, 0 < w x := fun x ↦ pow_pos (one_div_pos.mpr hD_pos) (ℓ x)
  let Z : ℝ := ∑ y : X, w y
  have hZ_pos : 0 < Z :=
    (hw_pos x₀).trans_le (Finset.single_le_sum (fun y _ ↦ (hw_pos y).le) (Finset.mem_univ x₀))
  have hkl_nn : 0 ≤ (∑ x : X, w x * klFun ((p x).toReal / (w x / Z))) / Z :=
    div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw_pos x).le
      (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (div_pos (hw_pos x) hZ_pos).le))) hZ_pos.le
  have hlogZ_np : Real.log Z ≤ 0 := Real.log_nonpos hZ_pos.le hKraft
  have hid := expectedCodeLength_sub_pmfEntropyBase_mul_log hD p ℓ
  dsimp only [w, Z] at hkl_nn hlogZ_np
  have hprod_nn : 0 ≤ Real.log D * (expectedCodeLength p ℓ - pmfEntropyBase D p) := by linarith
  linarith [nonneg_of_mul_nonneg_right hprod_nn hlogD_pos]

/-- **$D$-adic equality characterization in Shannon's converse**: under Kraft's inequality
$\sum_{x \in X} D^{-\ell(x)} \le 1$ ($D \ge 2$), $L(p, \ell) = H_D(p)$ holds if and only if
$p(x) = D^{-\ell(x)}$ for every $x \in X$. -/
theorem expectedCodeLength_eq_pmfEntropyBase_iff {D : ℕ} (hD : 2 ≤ D) (p : PMF X) {ℓ : X → ℕ}
    (hKraft : ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1) :
    expectedCodeLength p ℓ = pmfEntropyBase D p ↔
      ∀ x : X, (p x).toReal = (1 / (D : ℝ)) ^ ℓ x := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let w : X → ℝ := fun x ↦ (1 / (D : ℝ)) ^ ℓ x
  have hw_pos : ∀ x, 0 < w x := fun x ↦ pow_pos (one_div_pos.mpr hD_pos) (ℓ x)
  let Z : ℝ := ∑ y : X, w y
  have hZ_pos : 0 < Z :=
    (hw_pos x₀).trans_le (Finset.single_le_sum (fun y _ ↦ (hw_pos y).le) (Finset.mem_univ x₀))
  constructor
  · intro heq
    have hid := expectedCodeLength_sub_pmfEntropyBase_mul_log hD p ℓ
    rw [heq, sub_self, mul_zero] at hid
    have hterm_nn : ∀ x : X, 0 ≤ w x * klFun ((p x).toReal / (w x / Z)) := fun x ↦
      mul_nonneg (hw_pos x).le (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg
        (div_pos (hw_pos x) hZ_pos).le))
    have hkl_nn : 0 ≤ (∑ x : X, w x * klFun ((p x).toReal / (w x / Z))) / Z :=
      div_nonneg (Finset.sum_nonneg fun x _ ↦ hterm_nn x) hZ_pos.le
    have hlogZ_np : Real.log Z ≤ 0 := Real.log_nonpos hZ_pos.le hKraft
    dsimp only [w, Z] at hkl_nn hlogZ_np
    have hlogZ_zero : Real.log Z = 0 := by dsimp only [Z, w]; linarith
    have hdiv_zero : (∑ x : X, w x * klFun ((p x).toReal / (w x / Z))) / Z = 0 := by
      dsimp only [Z, w]; linarith
    have hZ_eq_one : Z = 1 :=
      (Real.log_eq_zero.mp hlogZ_zero).resolve_left hZ_pos.ne' |>.resolve_right (by linarith)
    have hsum_zero : ∑ x : X, w x * klFun ((p x).toReal / (w x / Z)) = 0 :=
      (div_eq_zero_iff.mp hdiv_zero).resolve_right hZ_pos.ne'
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hsum_zero
    intro x
    have hkl_x : klFun ((p x).toReal / (w x / Z)) = 0 :=
      (mul_eq_zero.mp (hall_zero x (Finset.mem_univ x))).resolve_left (hw_pos x).ne'
    have hratio_one := (klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg
      (div_pos (hw_pos x) hZ_pos).le)).mp hkl_x
    rwa [hZ_eq_one, div_one, div_eq_one_iff_eq (hw_pos x).ne'] at hratio_one
  · intro hp
    have hZ_eq_one : ∑ y : X, (1 / (D : ℝ)) ^ ℓ y = 1 := by
      simp_rw [← hp]; exact p.sum_toReal_eq_one
    have hid := expectedCodeLength_sub_pmfEntropyBase_mul_log hD p ℓ
    have hsum_zero : ∑ x : X, (1 / (D : ℝ)) ^ ℓ x *
        klFun ((p x).toReal / ((1 / (D : ℝ)) ^ ℓ x / ∑ y : X, (1 / (D : ℝ)) ^ ℓ y)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [hZ_eq_one, div_one, hp x, div_self (hw_pos x).ne', klFun_one, mul_zero]
    rw [hsum_zero, zero_div, hZ_eq_one, Real.log_one, sub_zero] at hid
    linarith [(mul_eq_zero.mp hid).resolve_left hlogD_pos.ne']

/-- Every injective uniquely decodable source code over `2 ≤ Fintype.card A` satisfies
$H_{|A|}(p) \le L(p, |c|)$. -/
theorem IsUniquelyDecodableCode.pmfEntropyBase_le_expectedCodeLength [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    pmfEntropyBase (Fintype.card A) p ≤ expectedCodeLength p (fun x ↦ (c x).length) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact InformationTheory.pmfEntropyBase_le_expectedCodeLength hA p
    hc.sum_one_div_card_pow_length_le_one

/-- Every injective prefix-free source code over `2 ≤ Fintype.card A` satisfies
$H_{|A|}(p) \le L(p, |c|)$. -/
theorem IsPrefixFreeCode.pmfEntropyBase_le_expectedCodeLength [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) {c : X → List A} (hc : IsPrefixFreeCode c) :
    pmfEntropyBase (Fintype.card A) p ≤ expectedCodeLength p (fun x ↦ (c x).length) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact InformationTheory.pmfEntropyBase_le_expectedCodeLength hA p
    hc.sum_one_div_card_pow_length_le_one

/-- When `∀ x, p x ≠ 0` and $D \ge 2$, the Shannon ceiling codeword lengths satisfy Kraft's
inequality $\sum_{x \in X} D^{-\ell_{\mathrm{Sh},D}(p, x)} \le 1$. -/
theorem sum_one_div_pow_shannonCodeLength_le_one {D : ℕ} (hD : 2 ≤ D) {p : PMF X}
    (hp : ∀ x : X, p x ≠ 0) :
    ∑ x : X, (1 / (D : ℝ)) ^ shannonCodeLength D p x ≤ 1 := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq p.sum_toReal_eq_one
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
  rw [shannonCodeLength_of_ne_zero D (hp x)]
  set k := ⌈-Real.log (p x).toReal / Real.log D⌉₊
  have hmul : -Real.log (p x).toReal ≤ (k : ℝ) * Real.log D :=
    (div_le_iff₀ hlogD_pos).mp (Nat.le_ceil _)
  have hexp := Real.exp_le_exp.mpr (show -(k : ℝ) * Real.log D ≤ Real.log (p x).toReal by linarith)
  rw [Real.exp_log hpx_pos] at hexp
  have hexp_lhs : Real.exp (-(k : ℝ) * Real.log D) = (1 / (D : ℝ)) ^ k := by
    rw [← Real.exp_log (pow_pos (one_div_pos.mpr hD_pos) k), Real.log_pow, one_div, Real.log_inv]
    congr 1; ring
  rwa [hexp_lhs] at hexp

/-- When `∀ x, p x ≠ 0` and $D \ge 2$, $L(p, \ell_{\mathrm{Sh},D}(p)) < H_D(p) + 1$. -/
theorem expectedCodeLength_shannonCodeLength_lt {D : ℕ} (hD : 2 ≤ D) {p : PMF X}
    (hp : ∀ x : X, p x ≠ 0) :
    expectedCodeLength p (shannonCodeLength D p) < pmfEntropyBase D p + 1 := by
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have hlt_sum : ∑ x : X, (p x).toReal * (shannonCodeLength D p x : ℝ) <
      ∑ x : X, (p x).toReal * (-Real.log (p x).toReal / Real.log D + 1) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨x₀, Finset.mem_univ x₀⟩ fun x _ ↦ ?_
    have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x) (p.apply_ne_top x)
    have hpx_le1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    have hratio_nn : 0 ≤ -Real.log (p x).toReal / Real.log D :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpx_pos.le hpx_le1)) hlogD_pos.le
    rw [shannonCodeLength_of_ne_zero D (hp x)]
    exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hratio_nn) hpx_pos
  have hrhs : ∑ x : X, (p x).toReal * (-Real.log (p x).toReal / Real.log D + 1) =
      pmfEntropyBase D p + 1 := by
    have hcongr : ∀ x : X, (p x).toReal * (-Real.log (p x).toReal / Real.log D + 1) =
        Real.negMulLog (p x).toReal / Real.log D + (p x).toReal := fun x ↦ by
      rw [Real.negMulLog_def]; ring
    simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_div, p.sum_toReal_eq_one,
      pmfEntropyBase_def]
  exact hlt_sum.trans_eq hrhs

/-- **Shannon–Fano ceiling code upper bound**: for full-support `p : PMF X` and
`2 ≤ Fintype.card A`, there exists an injective prefix-free code `c : X → List A` realizing
`shannonCodeLength (Fintype.card A) p` with $H_{|A|}(p) \le L(p, |c|) < H_{|A|}(p) + 1$. -/
theorem exists_isPrefixFreeCode_shannon_bounds [Fintype A] (hA : 2 ≤ Fintype.card A)
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    ∃ c : X → List A, IsPrefixFreeCode c ∧
      (∀ x : X, (c x).length = shannonCodeLength (Fintype.card A) p x) ∧
      pmfEntropyBase (Fintype.card A) p ≤ expectedCodeLength p (fun x ↦ (c x).length) ∧
      expectedCodeLength p (fun x ↦ (c x).length) < pmfEntropyBase (Fintype.card A) p + 1 := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, hpf, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one
    (shannonCodeLength (Fintype.card A) p) (sum_one_div_pow_shannonCodeLength_le_one hA hp)
  refine ⟨c, hpf, hlen, hpf.pmfEntropyBase_le_expectedCodeLength hA p, ?_⟩
  rw [funext hlen]; exact expectedCodeLength_shannonCodeLength_lt hA hp

/-- Restricting `p : PMF X` to `p.support` preserves base-$D$ Shannon entropy. -/
theorem pmfEntropyBase_restrictSupport (D : ℕ) (p : PMF X) [Fintype p.support] :
    pmfEntropyBase D p.restrictSupport = pmfEntropyBase D p := by
  classical
  simp only [pmfEntropyBase_def, PMF.restrictSupport_apply]; congr 1
  let s : Finset X := p.support.toFinset
  have hs : ∀ x : X, x ∉ s → Real.negMulLog (p x).toReal = 0 := fun x hx ↦ by
    have hpx : p x = 0 := by simpa [s] using hx
    simp [hpx]
  rw [← Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ hs x hx, ← Finset.sum_coe_sort s]
  let e : ↥p.support ≃ ↥s :=
    { toFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mp x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact e.sum_comp fun x : ↥s ↦ Real.negMulLog (p x.val).toReal

/-- Support-restricted Shannon source coding bound on `p.restrictSupport` for arbitrary `p`. -/
theorem exists_isPrefixFreeCode_restrictSupport_shannon_bounds [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) [Fintype p.support] :
    ∃ c : p.support → List A, IsPrefixFreeCode c ∧
      (∀ x : p.support, (c x).length = shannonCodeLength (Fintype.card A) p.restrictSupport x) ∧
      pmfEntropyBase (Fintype.card A) p ≤
        expectedCodeLength p.restrictSupport (fun x ↦ (c x).length) ∧
      expectedCodeLength p.restrictSupport (fun x ↦ (c x).length) <
        pmfEntropyBase (Fintype.card A) p + 1 := by
  obtain ⟨c, hpf, hlen, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_shannon_bounds hA p.restrictSupport_apply_ne_zero
  rw [pmfEntropyBase_restrictSupport] at hlo hhi
  exact ⟨c, hpf, hlen, hlo, hhi⟩

/-- Support-restricted Shannon source coding bound for arbitrary `p : PMF X`, summed directly over
the positive-mass support $S_p = \{x \in X : p(x) > 0\}$. -/
theorem exists_isPrefixFreeCode_support_sum_bounds [Fintype A] (hA : 2 ≤ Fintype.card A)
    (p : PMF X) :
    ∃ c : p.support → List A, IsPrefixFreeCode c ∧
      pmfEntropyBase (Fintype.card A) p ≤
        (∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0) ∧
      (∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0) <
        pmfEntropyBase (Fintype.card A) p + 1 := by
  classical
  obtain ⟨c, hpf, _, hlo, hhi⟩ := exists_isPrefixFreeCode_restrictSupport_shannon_bounds hA p
  have hsum : expectedCodeLength p.restrictSupport (fun x ↦ (c x).length) =
      ∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0 := by
    rw [expectedCodeLength_def]
    let s : Finset X := p.support.toFinset
    let f : X → ℝ := fun x ↦ if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0
    have hs : ∀ x : X, x ∉ s → f x = 0 := fun x hx ↦ by
      have hpx : p x = 0 := by simpa [s] using hx
      simp [f, hpx]
    rw [show (∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0) =
        ∑ x : X, f x from rfl,
      ← Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ hs x hx, ← Finset.sum_coe_sort s]
    let e : ↥p.support ≃ ↥s :=
      { toFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mpr x.property⟩
        invFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mp x.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx_ne : p x.val ≠ 0 := x.property; simp [e, f, hx_ne]
  rw [hsum] at hlo hhi; exact ⟨c, hpf, hlo, hhi⟩

end SourceCodingBounds

/-! ### Product additivity and block-coding asymptotic optimality -/

section BlockCoding

private lemma negMulLog_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) :
    Real.negMulLog (∏ i ∈ s, u i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, u j) * Real.negMulLog (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.negMulLog_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have herase : (insert a s).erase i = insert a (s.erase i) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]; grind
    rw [herase, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

/-- Product additivity of base-$D$ Shannon entropy across a finite indexed product `PMF.pi p`. -/
theorem pmfEntropyBase_pi {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (D : ℕ) (p : ∀ i, PMF (α i)) :
    pmfEntropyBase D (PMF.pi p) = ∑ i : ι, pmfEntropyBase D (p i) := by
  simp only [pmfEntropyBase_def, ← Finset.sum_div]; congr 1
  have hterm : ∀ f : ∀ i, α i, Real.negMulLog (PMF.pi p f).toReal =
      ∑ i, (∏ j ∈ Finset.univ.erase i, (p j (f j)).toReal) * Real.negMulLog (p i (f i)).toReal :=
    fun f ↦ by rw [PMF.pi_apply, ENNReal.toReal_prod, negMulLog_prod_finset]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.val) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (x : α i) (g : ∀ j : {j // j ≠ i}, α j.val),
      (∏ j ∈ Finset.univ.erase i, (p j (eqv (x, g) j)).toReal) *
          Real.negMulLog (p i (eqv (x, g) i)).toReal =
        (∏ j : {j // j ≠ i}, (p j.val (g j)).toReal) * Real.negMulLog (p i x).toReal := by
    intro x g
    have hi : eqv (x, g) i = x := by simp [eqv]
    rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
        invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [eqv, esub, j.property]
  simp_rw [hsplit, ← Finset.sum_mul]
  have hsum_rest :
      (∑ g : ∀ j : {j // j ≠ i}, α j.val, ∏ j : {j // j ≠ i}, (p j.val (g j)).toReal) = 1 := by
    have hpi_sub : ∀ g : ∀ j : {j // j ≠ i}, α j.val,
        ∏ j : {j // j ≠ i}, (p j.val (g j)).toReal =
          (PMF.pi (fun j : {j // j ≠ i} ↦ p j.val) g).toReal := fun g ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hpi_sub]; exact (PMF.pi fun j : {j // j ≠ i} ↦ p j.val).sum_toReal_eq_one
  simp_rw [hsum_rest, one_mul]

/-- Base-$D$ Shannon entropy of the $n$-fold product $p^{\otimes n}$ on `Fin n → X` equals
$n \cdot H_D(p)$. -/
@[simp] theorem pmfEntropyBase_pi_const {X : Type*} [Fintype X] (D n : ℕ) (p : PMF X) :
    pmfEntropyBase D (PMF.pi fun _ : Fin n ↦ p) = n * pmfEntropyBase D p := by
  rw [pmfEntropyBase_pi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Block-coding converse lower bound for injective uniquely decodable block codes. -/
theorem IsUniquelyDecodableCode.pmfEntropyBase_le_blockRate {X A : Type*} [Fintype X] [Fintype A]
    {n : ℕ} (hn : 1 ≤ n) (hA : 2 ≤ Fintype.card A) (p : PMF X)
    {c : (Fin n → X) → List A} (hc : IsUniquelyDecodableCode c) :
    pmfEntropyBase (Fintype.card A) p ≤
      expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (c u).length) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle := hc.pmfEntropyBase_le_expectedCodeLength hA (PMF.pi fun _ : Fin n ↦ p)
  rw [pmfEntropyBase_pi_const] at hle
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- Block-coding converse lower bound for injective prefix-free block codes. -/
theorem IsPrefixFreeCode.pmfEntropyBase_le_blockRate {X A : Type*} [Fintype X] [Fintype A]
    {n : ℕ} (hn : 1 ≤ n) (hA : 2 ≤ Fintype.card A) (p : PMF X)
    {c : (Fin n → X) → List A} (hc : IsPrefixFreeCode c) :
    pmfEntropyBase (Fintype.card A) p ≤
      expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (c u).length) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle := hc.pmfEntropyBase_le_expectedCodeLength hA (PMF.pi fun _ : Fin n ↦ p)
  rw [pmfEntropyBase_pi_const] at hle
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- **Shannon block-coding asymptotic optimality**: for full-support `p : PMF X`,
`2 ≤ Fintype.card A`, and `1 ≤ n`, there exists an injective prefix-free block code
`c : (Fin n → X) → List A` with
$H_{|A|}(p) \le \frac{1}{n} L(p^{\otimes n}, |c|) < H_{|A|}(p) + \frac{1}{n}$. -/
theorem exists_isPrefixFreeCode_blockRate_bounds {X A : Type*} [Fintype X] [Fintype A]
    {n : ℕ} (hn : 1 ≤ n) (hA : 2 ≤ Fintype.card A) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    ∃ c : (Fin n → X) → List A, IsPrefixFreeCode c ∧
      pmfEntropyBase (Fintype.card A) p ≤
        expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (c u).length) / n ∧
      expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (c u).length) / n <
        pmfEntropyBase (Fintype.card A) p + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨c, hpf, _, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_shannon_bounds hA (PMF.pi_apply_ne_zero fun (_ : Fin n) x ↦ hp x)
  rw [pmfEntropyBase_pi_const] at hlo hhi
  refine ⟨c, hpf, (le_div_iff₀ hn_pos).mpr (by linarith), (div_lt_iff₀ hn_pos).mpr ?_⟩
  exact hhi.trans_eq (by field_simp [hn_pos.ne'])

end BlockCoding

/-! ### Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section Witnesses

private lemma isUniquelyDecodable_of_reverse {α : Type*} {S : Set (List α)}
    (hrev : IsPrefixFree (List.reverse '' S)) (hε : [] ∉ S) : IsUniquelyDecodable S := by
  have hud_rev : IsUniquelyDecodable (List.reverse '' S) :=
    hrev.isUniquelyDecodable fun ⟨w, hw, hw0⟩ ↦ hε (List.reverse_eq_nil_iff.mp hw0 ▸ hw)
  intro L₁ L₂ hL₁ hL₂ hflat
  let R₁ : List (List α) := (L₁.map List.reverse).reverse
  let R₂ : List (List α) := (L₂.map List.reverse).reverse
  have hR : ∀ {L : List (List α)}, (∀ w ∈ L, w ∈ S) →
      ∀ w ∈ (L.map List.reverse).reverse, w ∈ List.reverse '' S := fun hL w hw ↦ by
    rcases List.mem_map.mp (List.mem_reverse.mp hw) with ⟨u, hu, rfl⟩
    exact ⟨u, hL u hu, rfl⟩
  have hflat_rev : ∀ L : List (List α),
      ((L.map List.reverse).reverse).flatten = L.flatten.reverse := fun L ↦ by
    induction L with
    | nil => simp
    | cons hd tl ih => simp [List.flatten_append, ih]
  have hReq : R₁ = R₂ := hud_rev R₁ R₂ (hR hL₁) (hR hL₂) (by rw [hflat_rev, hflat_rev, hflat])
  have hmap : L₁.map List.reverse = L₂.map List.reverse := by
    simpa [R₁, R₂] using congrArg List.reverse hReq
  exact List.map_injective_iff.mpr (fun _ _ h ↦ by simpa using congrArg List.reverse h) hmap

/-- Positive witness on `Bool → List Bool`: `b ↦ [b]` is both prefix-free and uniquely
decodable. -/
theorem exists_bool_isPrefixFreeCode :
    ∃ c : Bool → List Bool, IsPrefixFreeCode c ∧ IsUniquelyDecodableCode c := by
  let c : Bool → List Bool := fun b ↦ [b]
  have hpf : IsPrefixFreeCode c := isPrefixFreeCode_iff_forall_prefix.mpr fun b₁ b₂ ⟨t, ht⟩ ↦ by
    cases b₁ <;> cases b₂ <;> simp [c] at ht ⊢
  exact ⟨c, hpf, hpf.isUniquelyDecodableCode⟩

/-- Separating witness on `Bool → List Bool`: `false ↦ [false]`, `true ↦ [false, true]` is
uniquely decodable (`IsUniquelyDecodableCode`) but not prefix-free (`¬ IsPrefixFreeCode`). -/
theorem exists_bool_isUniquelyDecodableCode_not_isPrefixFreeCode :
    ∃ c : Bool → List Bool, IsUniquelyDecodableCode c ∧ ¬ IsPrefixFreeCode c := by
  let c : Bool → List Bool := fun b ↦ if b then [false, true] else [false]
  refine ⟨c, ⟨fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp [c] at h ⊢, ?_⟩, fun hpf ↦ ?_⟩
  · refine isUniquelyDecodable_of_reverse ?_ ?_
    · rintro _ ⟨_, ⟨b₁, rfl⟩, rfl⟩ _ ⟨_, ⟨b₂, rfl⟩, rfl⟩ ⟨t, ht⟩
      cases b₁ <;> cases b₂ <;> simp [c] at ht ⊢
    · rintro ⟨b, hb⟩; cases b <;> simp [c] at hb
  · have h := isPrefixFreeCode_iff_forall_prefix.mp hpf false true ⟨[true], rfl⟩
    simp at h

/-- Negative witness on `Bool → List Bool`: `false ↦ [false]`, `true ↦ [false, false]` is
injective yet fails `IsUniquelyDecodableCode`. -/
theorem exists_bool_not_isUniquelyDecodableCode :
    ∃ c : Bool → List Bool, Function.Injective c ∧ ¬ IsUniquelyDecodableCode c := by
  let c : Bool → List Bool := fun b ↦ if b then [false, false] else [false]
  refine ⟨c, fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp [c] at h ⊢, fun ⟨_, hud⟩ ↦ ?_⟩
  have heq := hud [[false], [false]] [[false, false]]
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hw
        subst hw; exact ⟨false, rfl⟩)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; exact ⟨true, rfl⟩) rfl
  simp at heq

/-- Dyadic optimality witness on `Fin 3`: `(1/2, 1/4, 1/4)` with code
`([false], [true, false], [true, true])` attains $L(p, |c|) = H_2(p) = 3/2$. -/
theorem exists_fin_three_dyadic_pmf_attaining_entropy :
    ∃ (p : PMF (Fin 3)) (c : Fin 3 → List Bool),
      IsPrefixFreeCode c ∧
        expectedCodeLength p (fun i ↦ (c i).length) = pmfEntropyBase 2 p ∧
        pmfEntropyBase 2 p = 3 / 2 := by
  let w : Fin 3 → ℝ≥0∞ := ![2⁻¹, 4⁻¹, 4⁻¹]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w]
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
    rw [add_assoc, ← h22, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
      ENNReal.inv_two_add_inv_two]
  let p : PMF (Fin 3) := PMF.ofFintype w hw_sum
  let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  have hpf : IsPrefixFreeCode c := isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
  have hp0 : (p 0).toReal = 1 / 2 := by simp [p, w]
  have hp1 : (p 1).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  have hp2 : (p 2).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  have hent : pmfEntropyBase 2 p = 3 / 2 := by
    rw [pmfEntropyBase_def, Fin.sum_univ_three, hp0, hp1, hp2]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h2ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Real.negMulLog_def, hlog2, hlog4, Nat.cast_ofNat]; field_simp [h2ne]; ring
  have hexp : expectedCodeLength p (fun i ↦ (c i).length) = 3 / 2 := by
    rw [expectedCodeLength_def, Fin.sum_univ_three, hp0, hp1, hp2]; simp [c]; norm_num
  exact ⟨p, c, hpf, hexp.trans hent.symm, hent⟩

/-- Non-dyadic strict-gap witness on `Bool`: for `(1/3, 2/3)`, every injective uniquely decodable
binary code `c : Bool → List Bool` satisfies $H_2(p) < L(p, |c|)$. -/
theorem exists_bool_pmf_strict_source_coding_gap :
    ∃ p : PMF Bool, ∀ c : Bool → List Bool, IsUniquelyDecodableCode c →
      pmfEntropyBase 2 p < expectedCodeLength p (fun b ↦ (c b).length) := by
  let w : Bool → ℝ≥0∞ := fun b ↦ if b then 1 / 3 else 2 / 3
  have hw_sum : ∑ b : Bool, w b = 1 := by
    rw [Fintype.sum_bool]; dsimp [w]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  let p : PMF Bool := PMF.ofFintype w hw_sum
  refine ⟨p, fun c hc ↦ ?_⟩
  have hle : pmfEntropyBase 2 p ≤ expectedCodeLength p (fun b ↦ (c b).length) := by
    simpa [Fintype.card_bool] using hc.pmfEntropyBase_le_expectedCodeLength (by simp) p
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hKraft : ∑ b : Bool, (1 / (2 : ℝ)) ^ (c b).length ≤ 1 := by
    simpa [Fintype.card_bool] using hc.sum_one_div_card_pow_length_le_one
  have hdyadic := (expectedCodeLength_eq_pmfEntropyBase_iff (by norm_num) p hKraft).mp heq.symm
  have hptrue : (p true).toReal = 1 / 3 := by simp [p, w]
  have heq_pow : (1 / 3 : ℝ) = (1 / 2 : ℝ) ^ (c true).length := hptrue ▸ hdyadic true
  have hmul : (2 : ℝ) ^ (c true).length = 3 := by
    have hpow_ne : (2 : ℝ) ^ (c true).length ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [one_div_pow] at heq_pow; field_simp [hpow_ne] at heq_pow; linarith
  have hnat : 2 ^ (c true).length = 3 := by exact_mod_cast hmul
  rcases Nat.eq_zero_or_pos (c true).length with hk0 | hkpos
  · rw [hk0] at hnat; omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rw [hm, pow_succ'] at hnat; omega

end Witnesses

end InformationTheory

end
