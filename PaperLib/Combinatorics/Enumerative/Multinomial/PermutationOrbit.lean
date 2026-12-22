module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Multiplicity Multisets, Permutation Orbits, and Multinomial Chu--Vandermonde Convolution

This module develops multiplicity multisets of finite multisets over arbitrary types (without
requiring decidable equality on the ambient carrier), indexed multiset multinomial coefficients and
their signed-integer tuple extension, the multinomial Chu--Vandermonde convolution together with
finitely supported integer-power identities, and the exact cardinality of permutation orbits and
multiset fibers of finite tuples:

1. **Multiplicity multisets (`PaperLib.Multiset.multiplicityMultiset`)**: for `s : Multiset α`
   over any type `α`, `s.multiplicityMultiset : Multiset ℕ` collects the positive multiplicities of
   the distinct elements of `s`, with sum `s.card`, cardinality `s.toFinset.card`, injective
   invariance, bridges to `Multiset.countPerms` and `Nat.multinomial`, factorial clearing,
   positivity, rigidity (`s.multiplicityMultiset.multinomial = 1 ↔ ∀ a ∈ s, ∀ b ∈ s, a = b`), and
   tuple permutation characterization for `Finset.univ.val.map` and `(List.ofFn · : Multiset α)`.
2. **Indexed and signed multinomial coefficients (`PaperLib.Nat.multisetChoose`,
   `PaperLib.Nat.signedMultinomial`)**: `PaperLib.Nat.multisetChoose m S` equals `S.multinomial`
   when `S.sum = m` and `0` otherwise, while `PaperLib.Nat.signedMultinomial m z` extends this to
   `z : ι → ℤ`. We prove factorial identities, filtered `Finset.piAntidiag` and unconditional
   `finsum` multinomial Chu--Vandermonde convolutions, the `finsum` multinomial theorem, and
   single- and double-`finsum` expansions of `Fintype.card ι ^ m` and `Fintype.card ι ^ (m₁ + m₂)`.
3. **Permutation orbits and multiset fibers (`PaperLib.Set.ncard_map_univ_eq`,
   `PaperLib.Set.ncard_permOrbit`)**: for `[Fintype ι]` and arbitrary `α`,
   `{ u : ι → α | Finset.univ.val.map u = s }` and `{ u : ι → α | ∃ σ : Equiv.Perm ι, u = v ∘ σ }`
   are finite with `Set.ncard` equal to
   `PaperLib.Nat.multisetChoose (Fintype.card ι) s.multiplicityMultiset`, together with `Fin n`
   specializations.

## Main definitions

- `PaperLib.Multiset.multiplicityMultiset`: positive-multiplicity multiset of a finite multiset.
- `PaperLib.Nat.multisetChoose`: indexed multiset multinomial coefficient equal to `S.multinomial`
  when `S.sum = m` and `0` otherwise.
- `PaperLib.Nat.signedMultinomial`: signed-integer tuple extension of
  `PaperLib.Nat.multisetChoose`.

## Main results

- `PaperLib.Multiset.multiplicityMultiset_def`, `PaperLib.Multiset.multiplicityMultiset_zero`,
  `PaperLib.Multiset.multiplicityMultiset_singleton`,
  `PaperLib.Multiset.multiplicityMultiset_replicate`, `PaperLib.Multiset.sum_multiplicityMultiset`,
  `PaperLib.Multiset.card_multiplicityMultiset`,
  `PaperLib.Multiset.pos_of_mem_multiplicityMultiset`,
  `PaperLib.Multiset.multiplicityMultiset_map_of_injective`,
  `PaperLib.Multiset.multiplicityMultiset_equiv`,
  `PaperLib.Multiset.multinomial_multiplicityMultiset`,
  `PaperLib.Multiset.multinomial_multiplicityMultiset_eq_natMultinomial`,
  `PaperLib.Multiset.prod_factorial_mul_multinomial_multiplicityMultiset`,
  `PaperLib.Multiset.multinomial_multiplicityMultiset_pos`,
  `PaperLib.Multiset.one_le_multinomial_multiplicityMultiset`,
  `PaperLib.Multiset.multinomial_multiplicityMultiset_eq_one_iff`,
  `PaperLib.Multiset.map_univ_comp_perm`, `PaperLib.Multiset.coe_ofFn_comp_perm`,
  `PaperLib.Multiset.map_univ_eq_iff_exists_perm`,
  `PaperLib.Multiset.coe_ofFn_eq_iff_exists_perm`: multiplicity multisets, rigidity, and tuple
  permutations.
- `PaperLib.Nat.multisetChoose_def`, `PaperLib.Nat.multisetChoose_of_sum_eq`,
  `PaperLib.Nat.multisetChoose_of_sum_ne`, `PaperLib.Nat.multisetChoose_sum`,
  `PaperLib.Nat.multisetChoose_multiplicityMultiset`, `PaperLib.Nat.multisetChoose_pos_iff`,
  `PaperLib.Nat.multisetChoose_eq_zero_iff`, `PaperLib.Nat.prod_factorial_mul_multisetChoose`,
  `PaperLib.Nat.multisetChoose_eq_factorial_div`, `PaperLib.Nat.multisetChoose_map_eq_multinomial`,
  `PaperLib.Nat.multisetChoose_coe_ofFn_eq_multinomial`: indexed multiset multinomial coefficients
  and factorial formulas.
- `PaperLib.Nat.signedMultinomial_def`, `PaperLib.Nat.signedMultinomial_natCast`,
  `PaperLib.Nat.signedMultinomial_of_neg`, `PaperLib.Nat.signedMultinomial_sub_of_le`,
  `PaperLib.Nat.signedMultinomial_sub_of_not_le`, `PaperLib.Nat.multinomial_add_eq_sum_piAntidiag`,
  `PaperLib.Nat.multisetChoose_add_eq_finsum`, `PaperLib.Nat.sum_pow_eq_finsum_multisetChoose`,
  `PaperLib.Nat.card_pow_eq_finsum_multisetChoose`,
  `PaperLib.Nat.card_pow_add_eq_finsum_mul_signedMultinomial`: signed multinomial coefficients,
  Chu--Vandermonde convolution, and integer-power expansions.
- `PaperLib.Set.finite_permOrbit`, `PaperLib.Set.finite_map_univ_eq`,
  `PaperLib.Set.ncard_map_univ_eq`, `PaperLib.Set.ncard_permOrbit`,
  `PaperLib.Set.finite_coe_ofFn_eq`, `PaperLib.Set.ncard_coe_ofFn_eq`,
  `PaperLib.Set.ncard_permOrbit_fin`: finiteness and cardinality of orbits and multiset fibers.

## References

- Miklós Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC, 2022,
  DOI `10.1201/9780429274107`.
- Charalambos A. Charalambides, *Enumerative Combinatorics*, Chapman and Hall/CRC, 2018,
  DOI `10.1201/9781315273112`.
- Louis Comtet, *Advanced Combinatorics*, Springer, 1974, DOI `10.1007/978-94-010-2196-8`.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 2011,
  DOI `10.1017/cbo9781139058520`.
- J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Cambridge University Press, 2001,
  DOI `10.1017/cbo9780511987045`.
* Shoichi Kamada, *Identities that represent powers of positive integers using multinomial
  coefficients*, arXiv:2603.17332 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace PaperLib

/-! ### Multiplicity multisets and permutation characterization of tuples -/

namespace Multiset

private lemma multinomial_map_finset_val {ι : Type*} (s : Finset ι) (r : ι → ℕ) :
    (s.val.map r).multinomial = Nat.multinomial s r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.cons_val, Multiset.map_cons, Multiset.multinomial_cons, ih,
      Nat.multinomial_cons hat]
    rfl

private lemma prod_map_factorial_mul_multinomial (S : Multiset ℕ) :
    (S.map Nat.factorial).prod * S.multinomial = S.sum ! := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.multinomial_cons]
    calc
      x ! * (m.map Nat.factorial).prod * ((x + m.sum).choose x * m.multinomial)
        = (x + m.sum).choose m.sum * x ! * ((m.map Nat.factorial).prod * m.multinomial) := by
          rw [Nat.choose_symm_add]; ring
      _ = (x + m.sum)! := by rw [ih, Nat.add_choose_mul_factorial_mul_factorial]

private lemma card_filter_eq_count_map_univ {ι α : Type*} [Fintype ι] [DecidableEq α]
    (v : ι → α) (a : α) [DecidablePred fun x ↦ v x = a] :
    (Finset.univ.filter fun x ↦ v x = a).card = (Finset.univ.val.map v).count a := by
  rw [Multiset.count_map]
  change (Finset.univ.filter fun x ↦ v x = a).card = (Finset.univ.filter fun x ↦ a = v x).card
  congr 1; ext i; simp [eq_comm]

/-- The multiplicity multiset $\mathrm{Mult}(s) = \{\mathrm{mult}_s(a) : a \in \mathrm{supp}(s)\}$
of a finite multiset `s : Multiset α`, defined without requiring `[DecidableEq α]`. -/
noncomputable def multiplicityMultiset {α : Type*} (s : Multiset α) : Multiset ℕ := by
  classical exact s.toFinset.val.map s.count

/-- Unfolding identity expressing `PaperLib.Multiset.multiplicityMultiset` via `s.toFinset` and
`s.count`. -/
theorem multiplicityMultiset_def {α : Type*} [DecidableEq α] (s : Multiset α) :
    multiplicityMultiset s = s.toFinset.val.map s.count := by
  unfold multiplicityMultiset; congr!

/-- The multiplicity multiset of the empty multiset is empty. -/
@[simp, grind =]
theorem multiplicityMultiset_zero {α : Type*} :
    multiplicityMultiset (0 : Multiset α) = 0 := by
  classical simp [multiplicityMultiset_def]

/-- The multiplicity multiset of a singleton multiset `{a}` is `{1}`. -/
@[simp, grind =]
theorem multiplicityMultiset_singleton {α : Type*} (a : α) :
    multiplicityMultiset ({a} : Multiset α) = {1} := by
  classical simp [multiplicityMultiset_def]

/-- The multiplicity multiset of `Multiset.replicate n a` for `n ≠ 0` is `{n}`. -/
@[simp]
theorem multiplicityMultiset_replicate {α : Type*} {n : ℕ} (hn : n ≠ 0) (a : α) :
    multiplicityMultiset (Multiset.replicate n a) = {n} := by
  classical simp [multiplicityMultiset_def, Multiset.toFinset_replicate, hn]

/-- The sum of the entries of `multiplicityMultiset s` equals `s.card`. -/
@[simp, grind =]
theorem sum_multiplicityMultiset {α : Type*} (s : Multiset α) :
    (multiplicityMultiset s).sum = s.card := by
  classical rw [multiplicityMultiset_def]; exact Multiset.toFinset_sum_count_eq s

/-- The cardinality of `multiplicityMultiset s` equals `s.toFinset.card`. -/
theorem card_multiplicityMultiset {α : Type*} [DecidableEq α] (s : Multiset α) :
    (multiplicityMultiset s).card = s.toFinset.card := by
  rw [multiplicityMultiset_def, Multiset.card_map]; rfl

/-- Every multiplicity recorded in `multiplicityMultiset s` is strictly positive. -/
theorem pos_of_mem_multiplicityMultiset {α : Type*} {s : Multiset α} {k : ℕ}
    (hk : k ∈ multiplicityMultiset s) : 0 < k := by
  classical
  rw [multiplicityMultiset_def, Multiset.mem_map] at hk
  rcases hk with ⟨a, ha, rfl⟩
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)

/-- Mapping a multiset along an injective function preserves its multiplicity multiset. -/
theorem multiplicityMultiset_map_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (s : Multiset α) : multiplicityMultiset (s.map f) = multiplicityMultiset s := by
  classical
  rw [multiplicityMultiset_def, multiplicityMultiset_def]
  have hfin : (s.map f).toFinset = s.toFinset.map ⟨f, hf⟩ := by
    ext b; simp [Multiset.mem_toFinset]
  rw [hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ ↦ Multiset.count_map_eq_count' f s hf a

/-- Mapping a multiset along an equivalence preserves its multiplicity multiset. -/
@[simp]
theorem multiplicityMultiset_equiv {α β : Type*} (e : α ≃ β) (s : Multiset α) :
    multiplicityMultiset (s.map e) = multiplicityMultiset s :=
  multiplicityMultiset_map_of_injective e.injective s

/-- Bridge identifying `(multiplicityMultiset s).multinomial` with
`Nat.multinomial s.toFinset s.count`. -/
theorem multinomial_multiplicityMultiset_eq_natMultinomial {α : Type*} [DecidableEq α]
    (s : Multiset α) :
    (multiplicityMultiset s).multinomial = Nat.multinomial s.toFinset s.count := by
  rw [multiplicityMultiset_def, multinomial_map_finset_val]

/-- Bridge identifying `(multiplicityMultiset s).multinomial` with `s.countPerms`. -/
theorem multinomial_multiplicityMultiset {α : Type*} [DecidableEq α] (s : Multiset α) :
    (multiplicityMultiset s).multinomial = s.countPerms := by
  rw [multinomial_multiplicityMultiset_eq_natMultinomial, Multiset.countPerms,
    Finsupp.multinomial_eq]
  have hsupp : s.toFinsupp.support = s.toFinset := by ext a; simp
  rw [hsupp]
  exact Nat.multinomial_congr fun a _ ↦ (Multiset.toFinsupp_apply s a).symm

/-- Factorial-clearing identity for `(multiplicityMultiset s).multinomial`. -/
theorem prod_factorial_mul_multinomial_multiplicityMultiset {α : Type*} [DecidableEq α]
    (s : Multiset α) :
    (∏ a ∈ s.toFinset, (s.count a)!) * (multiplicityMultiset s).multinomial = s.card ! := by
  rw [multinomial_multiplicityMultiset_eq_natMultinomial, Nat.multinomial_spec,
    Multiset.toFinset_sum_count_eq]

/-- The multinomial coefficient of `multiplicityMultiset s` is strictly positive. -/
theorem multinomial_multiplicityMultiset_pos {α : Type*} (s : Multiset α) :
    0 < (multiplicityMultiset s).multinomial :=
  Multiset.multinomial_pos _

/-- The multinomial coefficient of `multiplicityMultiset s` is at least `1`. -/
theorem one_le_multinomial_multiplicityMultiset {α : Type*} (s : Multiset α) :
    1 ≤ (multiplicityMultiset s).multinomial :=
  multinomial_multiplicityMultiset_pos s

/-- Rigidity of `(multiplicityMultiset s).multinomial`: it equals `1` if and only if all elements
of `s` are equal. -/
@[grind =]
theorem multinomial_multiplicityMultiset_eq_one_iff {α : Type*} (s : Multiset α) :
    (multiplicityMultiset s).multinomial = 1 ↔ ∀ a ∈ s, ∀ b ∈ s, a = b := by
  classical
  refine ⟨fun h a ha b hb ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hab
    rw [multinomial_multiplicityMultiset, Multiset.countPerms_filter_ne a] at h
    have hca : 1 ≤ s.count a := Multiset.count_pos.mpr ha
    have hcb : 1 ≤ s.count b := Multiset.count_pos.mpr hb
    have hsum_le : s.count a + s.count b ≤ s.card := by
      have hpair : ({a, b} : Finset α) ⊆ s.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa using ‹_›
      calc
        s.count a + s.count b = ∑ x ∈ ({a, b} : Finset α), s.count x :=
          (Finset.sum_pair (f := s.count) hab).symm
        _ ≤ ∑ x ∈ s.toFinset, s.count x := Finset.sum_le_sum_of_subset hpair
        _ = s.card := Multiset.toFinset_sum_count_eq s
    obtain ⟨p, hp⟩ : ∃ p, s.count a = p + 1 := Nat.exists_eq_add_of_le' hca
    obtain ⟨q, hq⟩ : ∃ q, s.card = s.count a + (q + 1) := ⟨s.card - s.count a - 1, by omega⟩
    have hchoose : 2 ≤ s.card.choose (s.count a) := by
      rw [hq, hp, show p + 1 + (q + 1) = (p + q + 1) + 1 by omega, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      have h1 : 1 ≤ (p + q + 1).choose p := Nat.choose_pos (by omega)
      have h2 : 1 ≤ (p + q + 1).choose (p + 1) := Nat.choose_pos (by omega)
      omega
    have hrem : 1 ≤ (s.filter (a ≠ ·)).countPerms := by
      rw [← multinomial_multiplicityMultiset]; exact one_le_multinomial_multiplicityMultiset _
    have hge := Nat.mul_le_mul hchoose hrem
    omega
  · by_cases hs0 : s = 0
    · simp [hs0]
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs0
      have hs : s = Multiset.replicate s.card a :=
        Multiset.eq_replicate.mpr ⟨rfl, fun b hb ↦ hall b hb a ha⟩
      have hne : s.card ≠ 0 := by rwa [ne_eq, Multiset.card_eq_zero]
      rw [hs, multiplicityMultiset_replicate hne, Multiset.multinomial_singleton]

/-- Precomposing `v : ι → α` with `σ : Equiv.Perm ι` preserves `Finset.univ.val.map v`. -/
theorem map_univ_comp_perm {ι α : Type*} [Fintype ι] (v : ι → α) (σ : Equiv.Perm ι) :
    Finset.univ.val.map (v ∘ σ) = Finset.univ.val.map v := by
  have hperm : Finset.univ.val.map σ = Finset.univ.val := by
    change (Finset.univ.map σ.toEmbedding).val = Finset.univ.val; simp
  rw [← Multiset.map_map, hperm]

/-- Precomposing `v : Fin n → α` with `σ : Equiv.Perm (Fin n)` preserves
`(List.ofFn v : Multiset α)`. -/
theorem coe_ofFn_comp_perm {n : ℕ} {α : Type*} (v : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (v ∘ σ) : Multiset α) = (List.ofFn v : Multiset α) := by
  simpa only [Fin.univ_val_map] using map_univ_comp_perm v σ

/-- Two tuples `u, v : ι → α` on a finite index type induce the same multiset of entries if and
only if `u = v ∘ σ` for some permutation `σ : Equiv.Perm ι`. -/
theorem map_univ_eq_iff_exists_perm {ι α : Type*} [Fintype ι] {u v : ι → α} :
    Finset.univ.val.map u = Finset.univ.val.map v ↔ ∃ σ : Equiv.Perm ι, u = v ∘ σ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ map_univ_comp_perm v σ⟩
  have hcard : ∀ a : α, Fintype.card { i : ι // u i = a } = Fintype.card { i : ι // v i = a } :=
    fun a ↦ by
      rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_eq_count_map_univ,
        card_filter_eq_count_map_univ, h]
  exact ⟨Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a),
    funext fun i ↦ (Equiv.ofFiberEquiv_map _ i).symm⟩

/-- Two ordered tuples `u, v : Fin n → α` induce the same coerced multiset
`(List.ofFn · : Multiset α)` if and only if `u = v ∘ σ` for some `σ : Equiv.Perm (Fin n)`. -/
theorem coe_ofFn_eq_iff_exists_perm {n : ℕ} {α : Type*} {u v : Fin n → α} :
    (List.ofFn u : Multiset α) = (List.ofFn v : Multiset α) ↔
      ∃ σ : Equiv.Perm (Fin n), u = v ∘ σ := by
  simpa only [Fin.univ_val_map] using map_univ_eq_iff_exists_perm (u := u) (v := v)

end Multiset

/-! ### Indexed and signed multinomial coefficients and Chu--Vandermonde convolution -/

namespace Nat

/-- The indexed multiset multinomial coefficient $\binom{m}{S}$, equal to `S.multinomial` when
`S.sum = m` and `0` otherwise. -/
@[expose]
def multisetChoose (m : ℕ) (S : Multiset ℕ) : ℕ :=
  if S.sum = m then S.multinomial else 0

/-- Definitional unfolding identity for `PaperLib.Nat.multisetChoose`. -/
theorem multisetChoose_def (m : ℕ) (S : Multiset ℕ) :
    multisetChoose m S = if S.sum = m then S.multinomial else 0 := by
  unfold multisetChoose; rfl

/-- Evaluation of `PaperLib.Nat.multisetChoose m S` when `S.sum = m`. -/
@[simp]
theorem multisetChoose_of_sum_eq {m : ℕ} {S : Multiset ℕ} (h : S.sum = m) :
    multisetChoose m S = S.multinomial := by simp [multisetChoose_def, h]

/-- Vanishing of `PaperLib.Nat.multisetChoose m S` when `S.sum ≠ m`. -/
@[simp]
theorem multisetChoose_of_sum_ne {m : ℕ} {S : Multiset ℕ} (h : S.sum ≠ m) :
    multisetChoose m S = 0 := by simp [multisetChoose_def, h]

/-- Evaluating `PaperLib.Nat.multisetChoose` at top index `S.sum` recovers `S.multinomial`. -/
theorem multisetChoose_sum (S : Multiset ℕ) : multisetChoose S.sum S = S.multinomial :=
  multisetChoose_of_sum_eq rfl

/-- Evaluating `PaperLib.Nat.multisetChoose` at `s.card` and `Multiset.multiplicityMultiset s`
yields `(Multiset.multiplicityMultiset s).multinomial`. -/
theorem multisetChoose_multiplicityMultiset {α : Type*} (s : Multiset α) :
    multisetChoose s.card (Multiset.multiplicityMultiset s) =
      (Multiset.multiplicityMultiset s).multinomial :=
  multisetChoose_of_sum_eq (Multiset.sum_multiplicityMultiset s)

/-- Exact positivity characterization for `PaperLib.Nat.multisetChoose`. -/
@[simp, grind =]
theorem multisetChoose_pos_iff (m : ℕ) (S : Multiset ℕ) :
    0 < multisetChoose m S ↔ S.sum = m := by
  by_cases h : S.sum = m <;> simp [h, S.multinomial_pos]

/-- Exact vanishing characterization for `PaperLib.Nat.multisetChoose`. -/
@[simp, grind =]
theorem multisetChoose_eq_zero_iff (m : ℕ) (S : Multiset ℕ) :
    multisetChoose m S = 0 ↔ S.sum ≠ m := by
  by_cases h : S.sum = m <;> simp [h, S.multinomial_pos.ne']

/-- Factorial-clearing identity for `PaperLib.Nat.multisetChoose m S` when `S.sum = m`. -/
theorem prod_factorial_mul_multisetChoose {m : ℕ} {S : Multiset ℕ} (h : S.sum = m) :
    (S.map Nat.factorial).prod * multisetChoose m S = m ! := by
  rw [multisetChoose_of_sum_eq h, Multiset.prod_map_factorial_mul_multinomial, h]

/-- Explicit factorial-quotient formula for `PaperLib.Nat.multisetChoose m S` when `S.sum = m`. -/
theorem multisetChoose_eq_factorial_div {m : ℕ} {S : Multiset ℕ} (h : S.sum = m) :
    multisetChoose m S = m ! / (S.map Nat.factorial).prod := by
  have hpos : ∀ T : Multiset ℕ, 0 < (T.map Nat.factorial).prod := fun T ↦ by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]; exact Nat.mul_pos (Nat.factorial_pos a) ih
  rw [← prod_factorial_mul_multisetChoose h, Nat.mul_div_right _ (hpos S)]

/-- Bridge from `PaperLib.Nat.multisetChoose m (s.val.map r)` to `Nat.multinomial s r` when
`∑ i ∈ s, r i = m`. -/
theorem multisetChoose_map_eq_multinomial {ι : Type*} (s : Finset ι) (r : ι → ℕ) {m : ℕ}
    (h : ∑ i ∈ s, r i = m) :
    multisetChoose m (s.val.map r) = Nat.multinomial s r := by
  rw [multisetChoose_of_sum_eq h, Multiset.multinomial_map_finset_val]

/-- Bridge from `PaperLib.Nat.multisetChoose m (List.ofFn r : Multiset ℕ)` to
`Nat.multinomial Finset.univ r` when `∑ i, r i = m`. -/
theorem multisetChoose_coe_ofFn_eq_multinomial {s m : ℕ} {r : Fin s → ℕ} (h : ∑ i, r i = m) :
    multisetChoose m (List.ofFn r : Multiset ℕ) = Nat.multinomial Finset.univ r := by
  rw [← Fin.univ_val_map, multisetChoose_map_eq_multinomial Finset.univ r h]

/-- Concrete witness for `PaperLib.Nat.multisetChoose` at `m = 3`: `{2, 1}` yields `3` while
`{2, 2}` vanishes. -/
private theorem multisetChoose_three_witness :
    multisetChoose 3 ({2, 1} : Multiset ℕ) = 3 ∧
      multisetChoose 3 ({2, 2} : Multiset ℕ) = 0 :=
  ⟨by rw [multisetChoose_eq_factorial_div (by decide)]; decide,
    multisetChoose_of_sum_ne (by decide)⟩

/-- The signed-integer tuple multinomial coefficient $\binom{m}{z}$ for `z : ι → ℤ` on a finite
index type `ι`, equal to `PaperLib.Nat.multisetChoose m (Finset.univ.val.map r)` when `z` is the
integer cast of `r : ι → ℕ` and `0` whenever `z` has a negative entry. -/
noncomputable def signedMultinomial {ι : Type*} [Fintype ι] (m : ℕ) (z : ι → ℤ) : ℕ := by
  classical
  exact if h : ∃ r : ι → ℕ, ∀ i, (r i : ℤ) = z i then
    multisetChoose m (Finset.univ.val.map h.choose)
  else 0

/-- Unfolding identity for `PaperLib.Nat.signedMultinomial` given decidability of the
nonnegativity witness. -/
theorem signedMultinomial_def {ι : Type*} [Fintype ι] (m : ℕ) (z : ι → ℤ)
    [Decidable (∃ r : ι → ℕ, ∀ i, (r i : ℤ) = z i)] :
    signedMultinomial m z =
      if h : ∃ r : ι → ℕ, ∀ i, (r i : ℤ) = z i then
        multisetChoose m (Finset.univ.val.map h.choose)
      else 0 := by
  unfold signedMultinomial; congr!

private lemma signedMultinomial_of_exists {ι : Type*} [Fintype ι] (m : ℕ) {z : ι → ℤ} {r : ι → ℕ}
    (hr : ∀ i, (r i : ℤ) = z i) :
    signedMultinomial m z = multisetChoose m (Finset.univ.val.map r) := by
  classical
  have hex : ∃ r' : ι → ℕ, ∀ i, (r' i : ℤ) = z i := ⟨r, hr⟩
  rw [signedMultinomial_def]; split_ifs
  rw [show hex.choose = r from
    funext fun i ↦ Nat.cast_injective ((hex.choose_spec i).trans (hr i).symm)]

/-- Evaluating `PaperLib.Nat.signedMultinomial` on the integer cast of `r : ι → ℕ` recovers
`PaperLib.Nat.multisetChoose m (Finset.univ.val.map r)`. -/
@[simp]
theorem signedMultinomial_natCast {ι : Type*} [Fintype ι] (m : ℕ) (r : ι → ℕ) :
    signedMultinomial m (fun i ↦ (r i : ℤ)) = multisetChoose m (Finset.univ.val.map r) :=
  signedMultinomial_of_exists m fun _ ↦ rfl

/-- `PaperLib.Nat.signedMultinomial m z` vanishes whenever `z i < 0` for some coordinate `i`. -/
theorem signedMultinomial_of_neg {ι : Type*} [Fintype ι] (m : ℕ) {z : ι → ℤ} {i : ι}
    (hi : z i < 0) : signedMultinomial m z = 0 := by
  classical
  rw [signedMultinomial_def]; split_ifs with h
  · rcases h with ⟨r, hr⟩
    have hnonneg : (0 : ℤ) ≤ z i := hr i ▸ Nat.cast_nonneg (r i)
    omega
  · rfl

/-- When `∀ i, k i ≤ r i`, `PaperLib.Nat.signedMultinomial` on
`fun i ↦ (r i : ℤ) - (k i : ℤ)` agrees with
`PaperLib.Nat.multisetChoose m (Finset.univ.val.map (r - k))`. -/
theorem signedMultinomial_sub_of_le {ι : Type*} [Fintype ι] (m : ℕ) {r k : ι → ℕ}
    (hle : ∀ i, k i ≤ r i) :
    signedMultinomial m (fun i ↦ (r i : ℤ) - (k i : ℤ)) =
      multisetChoose m (Finset.univ.val.map (r - k)) :=
  signedMultinomial_of_exists m fun i ↦ by simp [Pi.sub_apply, Nat.cast_sub (hle i)]

/-- When `¬ ∀ i, k i ≤ r i`, `PaperLib.Nat.signedMultinomial` on
`fun i ↦ (r i : ℤ) - (k i : ℤ)` vanishes. -/
theorem signedMultinomial_sub_of_not_le {ι : Type*} [Fintype ι] (m : ℕ) {r k : ι → ℕ}
    (h : ¬ ∀ i, k i ≤ r i) :
    signedMultinomial m (fun i ↦ (r i : ℤ) - (k i : ℤ)) = 0 := by
  push Not at h; rcases h with ⟨i, hi⟩
  exact signedMultinomial_of_neg m (i := i) (by omega)

private lemma sum_sub_add_sum_of_le {ι : Type*} (s : Finset ι) {r k : ι → ℕ}
    (hle : ∀ i ∈ s, k i ≤ r i) : ∑ i ∈ s, (r - k) i + ∑ i ∈ s, k i = ∑ i ∈ s, r i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hle i hi)

private lemma sum_piAntidiag_prod_choose {α : Type*} [DecidableEq α] (s : Finset α) (r : α → ℕ)
    (m : ℕ) :
    ∑ k ∈ Finset.piAntidiag s m, ∏ i ∈ s, (r i).choose (k i) = (∑ i ∈ s, r i).choose m := by
  induction s using Finset.cons_induction generalizing m with
  | empty => cases m <;> simp
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.piAntidiag_cons hat, Finset.sum_disjiUnion, Nat.add_choose_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map, ← ih p.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hga : g a = 0 := by by_contra hne; exact hat ((Finset.mem_piAntidiag.mp hg).2 a hne)
    rw [Finset.prod_cons]
    simp only [addRightEmbedding_apply, Pi.add_apply, ↓reduceIte, hga, zero_add]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [ite_eq_right (ne_of_mem_of_not_mem hi hat), add_zero]

/-- Multinomial Chu--Vandermonde convolution over filtered `Finset.piAntidiag`: for
`r ∈ Finset.piAntidiag s (m₁ + m₂)`, `Nat.multinomial s r` equals the sum of
`Nat.multinomial s k * Nat.multinomial s (r - k)` over `k ∈ Finset.piAntidiag s m₁` with `k ≤ r`. -/
theorem multinomial_add_eq_sum_piAntidiag {α : Type*} [DecidableEq α] (s : Finset α) (m₁ m₂ : ℕ)
    {r : α → ℕ} (hr : r ∈ Finset.piAntidiag s (m₁ + m₂)) :
    Nat.multinomial s r =
      ∑ k ∈ (Finset.piAntidiag s m₁).filter (fun k ↦ ∀ i ∈ s, k i ≤ r i),
        Nat.multinomial s k * Nat.multinomial s (r - k) := by
  have hr_sum : ∑ i ∈ s, r i = m₁ + m₂ := (Finset.mem_piAntidiag.mp hr).1
  refine Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos s r) ?_
  rw [Nat.multinomial_spec, hr_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ (Finset.piAntidiag s m₁).filter (fun k ↦ ∀ i ∈ s, k i ≤ r i),
      (∏ i ∈ s, (r i)!) * (Nat.multinomial s k * Nat.multinomial s (r - k)) =
        m₁ ! * m₂ ! * ∏ i ∈ s, (r i).choose (k i) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    rcases hk with ⟨⟨hk_sum, -⟩, hle⟩
    have hk_sum' : ∑ i ∈ s, k i = m₁ := hk_sum
    have hrk_sum : ∑ i ∈ s, (r - k) i = m₂ := by
      have hadd := sum_sub_add_sum_of_le s hle; rw [hk_sum', hr_sum] at hadd; omega
    have hfac : ∏ i ∈ s, (r i)! =
        (∏ i ∈ s, (r i).choose (k i)) * (∏ i ∈ s, (k i)!) * ∏ i ∈ s, ((r - k) i)! := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Pi.sub_apply, Nat.choose_mul_factorial_mul_factorial (hle i hi)]
    calc
      (∏ i ∈ s, (r i)!) * (Nat.multinomial s k * Nat.multinomial s (r - k))
        = (∏ i ∈ s, (r i).choose (k i)) * ((∏ i ∈ s, (k i)!) * Nat.multinomial s k) *
            ((∏ i ∈ s, ((r - k) i)!) * Nat.multinomial s (r - k)) := by rw [hfac]; ring
      _ = m₁ ! * m₂ ! * ∏ i ∈ s, (r i).choose (k i) := by
          rw [Nat.multinomial_spec, Nat.multinomial_spec, hk_sum', hrk_sum]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfilter :
      ∑ k ∈ (Finset.piAntidiag s m₁).filter (fun k ↦ ∀ i ∈ s, k i ≤ r i),
          ∏ i ∈ s, (r i).choose (k i) =
        ∑ k ∈ Finset.piAntidiag s m₁, ∏ i ∈ s, (r i).choose (k i) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    rw [Finset.mem_filter] at hnot; push Not at hnot
    rcases hnot hk with ⟨i, hi, hlt⟩
    exact Finset.prod_eq_zero hi (Nat.choose_eq_zero_of_lt hlt)
  rw [hfilter, sum_piAntidiag_prod_choose, hr_sum,
    ← Nat.add_choose_mul_factorial_mul_factorial m₁ m₂, Nat.choose_symm_add]
  ring

private lemma mem_piAntidiag_univ_of_multisetChoose_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {k : ι → ℕ} (hk : multisetChoose m (Finset.univ.val.map k) ≠ 0) :
    k ∈ (Finset.univ : Finset ι).piAntidiag m := by
  rw [ne_eq, multisetChoose_eq_zero_iff, not_not] at hk
  simpa [Finset.mem_piAntidiag] using hk

/-- Unconditional finitely supported multinomial Chu--Vandermonde convolution over all tuples
`k : ι → ℕ` using `PaperLib.Nat.multisetChoose` and `PaperLib.Nat.signedMultinomial`. -/
theorem multisetChoose_add_eq_finsum {ι : Type*} [Fintype ι] (m₁ m₂ : ℕ) (r : ι → ℕ) :
    multisetChoose (m₁ + m₂) (Finset.univ.val.map r) =
      ∑ᶠ k : ι → ℕ,
        multisetChoose m₁ (Finset.univ.val.map k) *
          signedMultinomial m₂ (fun i ↦ (r i : ℤ) - (k i : ℤ)) := by
  classical
  have hsupp : Function.support
      (fun k : ι → ℕ ↦
        multisetChoose m₁ (Finset.univ.val.map k) *
          signedMultinomial m₂ (fun i ↦ (r i : ℤ) - (k i : ℤ))) ⊆
      ((Finset.univ : Finset ι).piAntidiag m₁ : Set (ι → ℕ)) := fun k hk ↦
    mem_piAntidiag_univ_of_multisetChoose_ne_zero (left_ne_zero_of_mul (Function.mem_support.mp hk))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  by_cases hr : ∑ i, r i = m₁ + m₂
  · rw [multisetChoose_map_eq_multinomial Finset.univ r hr,
      multinomial_add_eq_sum_piAntidiag (Finset.univ : Finset ι) m₁ m₂ (by simp [hr]),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_sum : ∑ i, k i = m₁ := (Finset.mem_piAntidiag.mp hk).1
    by_cases hle : ∀ i, k i ≤ r i
    · have hrk_sum : ∑ i, (r - k) i = m₂ := by
        have hadd := sum_sub_add_sum_of_le Finset.univ fun i _ ↦ hle i
        rw [hk_sum, hr] at hadd; omega
      split_ifs with hle_mem
      · rw [signedMultinomial_sub_of_le m₂ hle,
          multisetChoose_map_eq_multinomial Finset.univ k hk_sum,
          multisetChoose_map_eq_multinomial Finset.univ (r - k) hrk_sum]
      · exact absurd (fun i _ ↦ hle i) hle_mem
    · split_ifs with hle_mem
      · exact absurd (fun i ↦ hle_mem i (Finset.mem_univ i)) hle
      · rw [signedMultinomial_sub_of_not_le m₂ hle, mul_zero]
  · rw [multisetChoose_of_sum_ne (by simpa using hr)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_sum : ∑ i, k i = m₁ := (Finset.mem_piAntidiag.mp hk).1
    by_cases hle : ∀ i, k i ≤ r i
    · rw [signedMultinomial_sub_of_le m₂ hle]
      have hrk_ne : (Finset.univ.val.map (r - k)).sum ≠ m₂ := by
        change ∑ i, (r - k) i ≠ m₂
        intro hrk
        have hadd := sum_sub_add_sum_of_le Finset.univ fun i _ ↦ hle i
        rw [hrk, hk_sum] at hadd; omega
      rw [multisetChoose_of_sum_ne hrk_ne, mul_zero]
    · rw [signedMultinomial_sub_of_not_le m₂ hle, mul_zero]

/-- Finitely supported multinomial expansion of `(∑ i, x i) ^ m` over any commutative semiring `R`
indexed by all tuples `r : ι → ℕ`. -/
theorem sum_pow_eq_finsum_multisetChoose {ι R : Type*} [Fintype ι] [CommSemiring R] (x : ι → R)
    (m : ℕ) :
    (∑ i, x i) ^ m =
      ∑ᶠ r : ι → ℕ, (multisetChoose m (Finset.univ.val.map r) : R) * ∏ i, x i ^ r i := by
  classical
  have hsupp : Function.support
      (fun r : ι → ℕ ↦ (multisetChoose m (Finset.univ.val.map r) : R) * ∏ i, x i ^ r i) ⊆
      ((Finset.univ : Finset ι).piAntidiag m : Set (ι → ℕ)) := fun r hr ↦
    mem_piAntidiag_univ_of_multisetChoose_ne_zero fun hz ↦
      Function.mem_support.mp hr (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pow_eq_sum_piAntidiag]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [multisetChoose_map_eq_multinomial Finset.univ r (Finset.mem_piAntidiag.mp hr).1]

/-- Single-`finsum` representation of `Fintype.card ι ^ m` via `PaperLib.Nat.multisetChoose`. -/
theorem card_pow_eq_finsum_multisetChoose {ι : Type*} [Fintype ι] (m : ℕ) :
    Fintype.card ι ^ m = ∑ᶠ r : ι → ℕ, multisetChoose m (Finset.univ.val.map r) := by
  simpa using sum_pow_eq_finsum_multisetChoose (fun _ : ι ↦ (1 : ℕ)) m

/-- Double-`finsum` representation of `Fintype.card ι ^ (m₁ + m₂)` over pairs
`p = (r, k) : (ι → ℕ) × (ι → ℕ)` via Chu--Vandermonde convolution. -/
theorem card_pow_add_eq_finsum_mul_signedMultinomial {ι : Type*} [Fintype ι] (m₁ m₂ : ℕ) :
    Fintype.card ι ^ (m₁ + m₂) =
      ∑ᶠ p : (ι → ℕ) × (ι → ℕ),
        multisetChoose m₁ (Finset.univ.val.map p.2) *
          signedMultinomial m₂ (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) := by
  classical
  let A : Finset ((ι → ℕ) × (ι → ℕ)) :=
    ((Finset.univ : Finset ι).piAntidiag (m₁ + m₂)) ×ˢ ((Finset.univ : Finset ι).piAntidiag m₁)
  have hsupp : Function.support
      (fun p : (ι → ℕ) × (ι → ℕ) ↦
        multisetChoose m₁ (Finset.univ.val.map p.2) *
          signedMultinomial m₂ (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ))) ⊆ (A : Set _) := by
    rintro ⟨r, k⟩ hp
    rw [Function.mem_support] at hp
    have hk_mem := mem_piAntidiag_univ_of_multisetChoose_ne_zero (left_ne_zero_of_mul hp)
    have hsm : signedMultinomial m₂ (fun i ↦ (r i : ℤ) - (k i : ℤ)) ≠ 0 := right_ne_zero_of_mul hp
    have hle : ∀ i, k i ≤ r i := by
      by_contra hnot; exact hsm (signedMultinomial_sub_of_not_le m₂ hnot)
    rw [signedMultinomial_sub_of_le m₂ hle, ne_eq, multisetChoose_eq_zero_iff, not_not] at hsm
    have hrk_sum : ∑ i, (r - k) i = m₂ := hsm
    have hk_sum : ∑ i, k i = m₁ := (Finset.mem_piAntidiag.mp hk_mem).1
    have hadd := sum_sub_add_sum_of_le Finset.univ fun i _ ↦ hle i
    have hr_sum : ∑ i, r i = m₁ + m₂ := by rw [hrk_sum, hk_sum] at hadd; omega
    exact Finset.mem_product.mpr ⟨by simp [Finset.mem_piAntidiag, hr_sum], hk_mem⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product]
  have hinner : ∀ r ∈ (Finset.univ : Finset ι).piAntidiag (m₁ + m₂),
      ∑ k ∈ (Finset.univ : Finset ι).piAntidiag m₁,
          multisetChoose m₁ (Finset.univ.val.map k) *
            signedMultinomial m₂ (fun i ↦ (r i : ℤ) - (k i : ℤ)) =
        multisetChoose (m₁ + m₂) (Finset.univ.val.map r) := fun r _ ↦ by
    rw [multisetChoose_add_eq_finsum m₁ m₂ r]
    exact (finsum_eq_sum_of_support_subset _ fun k hk ↦
      mem_piAntidiag_univ_of_multisetChoose_ne_zero
        (left_ne_zero_of_mul (Function.mem_support.mp hk))).symm
  rw [Finset.sum_congr rfl hinner, card_pow_eq_finsum_multisetChoose]
  exact finsum_eq_sum_of_support_subset
    (fun r : ι → ℕ ↦ multisetChoose (m₁ + m₂) (Finset.univ.val.map r)) fun r hr ↦
    mem_piAntidiag_univ_of_multisetChoose_ne_zero (Function.mem_support.mp hr)

end Nat

/-! ### Finiteness and cardinality of permutation orbits and multiset fibers -/

namespace Set

private noncomputable def permStabilizerEquiv {ι α : Type*} [Fintype ι]
    [DecidableEq α] (v : ι → α) :
    { τ : Equiv.Perm ι // v ∘ τ = v } ≃
      ∀ a : (Finset.univ.val.map v).toFinset, Equiv.Perm { i : ι // v i = a.val } where
  toFun τ a :=
    { toFun := fun i ↦
        ⟨τ.val i.val, by
          simpa [Function.comp_apply, i.property] using congr_fun τ.property i.val⟩
      invFun := fun i ↦
        ⟨τ.val.symm i.val, by
          have h := congr_fun τ.property (τ.val.symm i.val)
          simpa [Function.comp_apply, i.property] using h.symm⟩
      left_inv := fun i ↦ Subtype.ext (τ.val.symm_apply_apply i.val)
      right_inv := fun i ↦ Subtype.ext (τ.val.apply_symm_apply i.val) }
  invFun π :=
    ⟨Equiv.ofFiberEquiv fun a ↦
        if ha : a ∈ (Finset.univ.val.map v).toFinset then π ⟨a, ha⟩ else Equiv.refl _,
      funext fun i ↦ Equiv.ofFiberEquiv_map _ i⟩
  left_inv τ := by ext i; simp [Equiv.ofFiberEquiv, Equiv.sigmaFiberEquiv]
  right_inv π := by
    ext ⟨a, ha⟩ ⟨i, hi⟩; dsimp only at hi ⊢; subst hi
    simp [Equiv.ofFiberEquiv, Equiv.sigmaFiberEquiv]

/-- The permutation orbit `{ u : ι → α | ∃ σ : Equiv.Perm ι, u = v ∘ σ }` of a tuple `v : ι → α`
on a finite index type is finite. -/
theorem finite_permOrbit {ι α : Type*} [Finite ι] (v : ι → α) :
    { u : ι → α | ∃ σ : Equiv.Perm ι, u = v ∘ σ }.Finite := by
  have heq : { u : ι → α | ∃ σ : Equiv.Perm ι, u = v ∘ σ } =
      (fun σ : Equiv.Perm ι ↦ v ∘ σ) '' Set.univ := by ext u; simp [eq_comm]
  rw [heq]; exact Set.finite_univ.image _

/-- Exact `Set.ncard` of the permutation orbit of `v : ι → α` on a finite index type. -/
theorem ncard_permOrbit {ι α : Type*} [Fintype ι] (v : ι → α) :
    { u : ι → α | ∃ σ : Equiv.Perm ι, u = v ∘ σ }.ncard =
      Nat.multisetChoose (Fintype.card ι)
        (Multiset.multiplicityMultiset (Finset.univ.val.map v)) := by
  classical
  let s : Multiset α := Finset.univ.val.map v
  let O : Finset (ι → α) := Finset.univ.image fun σ : Equiv.Perm ι ↦ v ∘ σ
  have hO : (O : Set (ι → α)) = { u : ι → α | ∃ σ : Equiv.Perm ι, u = v ∘ σ } := by
    ext u; simp [O, eq_comm]
  have hs_card : s.card = Fintype.card ι := by simp [s]
  rw [← hO, Set.ncard_coe_finset, ← hs_card, Nat.multisetChoose_multiplicityMultiset]
  have hstab_card :
      Fintype.card { τ : Equiv.Perm ι // v ∘ τ = v } = ∏ a ∈ s.toFinset, (s.count a)! := by
    rw [Fintype.card_congr (permStabilizerEquiv v), Fintype.card_pi,
      Finset.prod_coe_sort s.toFinset (fun x ↦ Fintype.card (Equiv.Perm { j : ι // v j = x }))]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Fintype.card_perm, Fintype.card_subtype, Multiset.card_filter_eq_count_map_univ]
  have hfiber : ∀ u ∈ O,
      (Finset.univ.filter fun σ : Equiv.Perm ι ↦ v ∘ σ = u).card =
        ∏ a ∈ s.toFinset, (s.count a)! := by
    intro u hu
    obtain ⟨σ₀, -, rfl⟩ := Finset.mem_image.mp hu
    rw [← hstab_card, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun σ ↦ ⟨σ.val * σ₀⁻¹, ?_⟩
        invFun := fun τ ↦ ⟨τ.val * σ₀, ?_⟩
        left_inv := fun σ ↦ Subtype.ext (inv_mul_cancel_right σ.val σ₀)
        right_inv := fun τ ↦ Subtype.ext (mul_inv_cancel_right τ.val σ₀) }
    · ext i; simpa [Function.comp_apply, Equiv.Perm.mul_apply] using congr_fun σ.property (σ₀⁻¹ i)
    · ext i; simpa [Function.comp_apply, Equiv.Perm.mul_apply] using congr_fun τ.property (σ₀ i)
  have horbit_stabilizer : (∏ a ∈ s.toFinset, (s.count a)!) * O.card = s.card ! := by
    have hpart := Finset.card_eq_sum_card_image (fun σ : Equiv.Perm ι ↦ v ∘ σ) Finset.univ
    rw [Finset.card_univ, Fintype.card_perm, ← hs_card] at hpart
    calc
      (∏ a ∈ s.toFinset, (s.count a)!) * O.card
        = ∑ _u ∈ O, ∏ a ∈ s.toFinset, (s.count a)! := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ u ∈ O, (Finset.univ.filter fun σ : Equiv.Perm ι ↦ v ∘ σ = u).card :=
            (Finset.sum_congr rfl hfiber).symm
      _ = s.card ! := hpart.symm
  refine Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos s.toFinset s.count) ?_
  rw [horbit_stabilizer, Multiset.prod_factorial_mul_multinomial_multiplicityMultiset s]

private lemma exists_map_univ_eq_of_card_eq {ι α : Type*} [Fintype ι] {s : Multiset α}
    (h : s.card = Fintype.card ι) : ∃ v : ι → α, Finset.univ.val.map v = s := by
  let e : ι ≃ Fin s.toList.length :=
    (Fintype.equivFin ι).trans (finCongr (by rw [Multiset.length_toList, h]))
  refine ⟨fun i ↦ s.toList.get (e i), ?_⟩
  have he : Finset.univ.val.map e = Finset.univ.val := by
    change (Finset.univ.map e.toEmbedding).val = Finset.univ.val; simp
  calc
    Finset.univ.val.map (fun i ↦ s.toList.get (e i))
      = (Finset.univ.val.map e).map s.toList.get := (Multiset.map_map _ _ _).symm
    _ = Finset.univ.val.map s.toList.get := by rw [he]
    _ = (List.ofFn s.toList.get : Multiset α) := Fin.univ_val_map s.toList.get
    _ = s := by rw [List.ofFn_get, Multiset.coe_toList]

/-- For any finite index type `ι` and `s : Multiset α`, `{ u : ι → α | Finset.univ.val.map u = s }`
is finite (without requiring `[Fintype α]` or `[DecidableEq α]`). -/
theorem finite_map_univ_eq {ι α : Type*} [Fintype ι] (s : Multiset α) :
    { u : ι → α | Finset.univ.val.map u = s }.Finite := by
  by_cases h : s.card = Fintype.card ι
  · obtain ⟨v, rfl⟩ := exists_map_univ_eq_of_card_eq h
    simp_rw [Multiset.map_univ_eq_iff_exists_perm]; exact finite_permOrbit v
  · have hempty : { u : ι → α | Finset.univ.val.map u = s } = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hu ↦ h (by rw [← hu, Multiset.card_map]; rfl)
    rw [hempty]; exact Set.finite_empty

/-- Exact `Set.ncard` of `{ u : ι → α | Finset.univ.val.map u = s }` over any type `α`. -/
theorem ncard_map_univ_eq {ι α : Type*} [Fintype ι] (s : Multiset α) :
    { u : ι → α | Finset.univ.val.map u = s }.ncard =
      Nat.multisetChoose (Fintype.card ι) (Multiset.multiplicityMultiset s) := by
  by_cases h : s.card = Fintype.card ι
  · obtain ⟨v, rfl⟩ := exists_map_univ_eq_of_card_eq h
    simp_rw [Multiset.map_univ_eq_iff_exists_perm]; exact ncard_permOrbit v
  · have hempty : { u : ι → α | Finset.univ.val.map u = s } = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hu ↦ h (by rw [← hu, Multiset.card_map]; rfl)
    rw [hempty, Set.ncard_empty, Nat.multisetChoose_of_sum_ne]
    rwa [Multiset.sum_multiplicityMultiset s]

/-- Finiteness of `{ u : Fin n → α | (List.ofFn u : Multiset α) = s }`. -/
theorem finite_coe_ofFn_eq {n : ℕ} {α : Type*} (s : Multiset α) :
    { u : Fin n → α | (List.ofFn u : Multiset α) = s }.Finite := by
  simpa only [← Fin.univ_val_map] using finite_map_univ_eq (ι := Fin n) s

/-- Exact `Set.ncard` of `{ u : Fin n → α | (List.ofFn u : Multiset α) = s }`. -/
theorem ncard_coe_ofFn_eq {n : ℕ} {α : Type*} (s : Multiset α) :
    { u : Fin n → α | (List.ofFn u : Multiset α) = s }.ncard =
      Nat.multisetChoose n (Multiset.multiplicityMultiset s) := by
  simpa only [← Fin.univ_val_map, Fintype.card_fin] using ncard_map_univ_eq (ι := Fin n) s

/-- Exact `Set.ncard` of the permutation orbit of an ordered tuple `v : Fin n → α`. -/
theorem ncard_permOrbit_fin {n : ℕ} {α : Type*} (v : Fin n → α) :
    { u : Fin n → α | ∃ σ : Equiv.Perm (Fin n), u = v ∘ σ }.ncard =
      Nat.multisetChoose n (Multiset.multiplicityMultiset (List.ofFn v : Multiset α)) := by
  simpa only [Fin.univ_val_map, Fintype.card_fin] using ncard_permOrbit v

/-- Concrete integer-tuple witnesses for `PaperLib.Set.ncard_coe_ofFn_eq` at `n = 3`:
`{-1, 0, 1}` has `6` ordered realizations in `Fin 3 → ℤ`, whereas `{1, 1, -1}` has `3`. -/
private theorem ncard_coe_ofFn_eq_int_witness :
    { u : Fin 3 → ℤ | (List.ofFn u : Multiset ℤ) = ({-1, 0, 1} : Multiset ℤ) }.ncard = 6 ∧
      { u : Fin 3 → ℤ | (List.ofFn u : Multiset ℤ) = ({1, 1, -1} : Multiset ℤ) }.ncard = 3 := by
  rw [ncard_coe_ofFn_eq, ncard_coe_ofFn_eq]
  refine ⟨?_, ?_⟩
  · have hm : Multiset.multiplicityMultiset ({-1, 0, 1} : Multiset ℤ) = {1, 1, 1} := by
      rw [Multiset.multiplicityMultiset_def]; decide
    rw [hm, Nat.multisetChoose_eq_factorial_div (by decide)]; decide
  · have hm : Multiset.multiplicityMultiset ({1, 1, -1} : Multiset ℤ) = {2, 1} := by
      rw [Multiset.multiplicityMultiset_def]; decide
    rw [hm, Nat.multisetChoose_eq_factorial_div (by decide)]; decide

end Set

end PaperLib
