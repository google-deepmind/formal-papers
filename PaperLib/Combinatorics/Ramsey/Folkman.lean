module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Quantitative Multicolor Folkman's Theorem and Hindman's Sum-Product Conjecture

This module develops two connected components of additive and multiplicative Ramsey theory:

1. **Monochromatic finite sums and Folkman numbers**: Monochromatic bounded finite-sum
   configurations (`Combinatorics.HasMonoFiniteSums`), the finite-sums Ramsey threshold predicate
   (`Combinatorics.IsFolkmanRamsey`), and the multicolor and symmetric Folkman numbers
   (`Combinatorics.multicolorFolkman`, `Combinatorics.folkmanNumber`).
2. **Superincreasing multicolor Folkman theorem**: Strong induction on the sum of target lengths
   via finitary multicolor van der Waerden (`PaperLib.Combinatorics.Ramsey.VanDerWaerden`)
   yields `Combinatorics.exists_mono_superincreasing_finiteSums`, threshold equivalence, palette
   invariance, monotonicity, the positive finitary bound (`Combinatorics.exists_folkman_bound_fin`),
   and infinitary additive and multiplicative corollaries.
3. **Exact small Folkman numbers and separation witnesses**: Evaluations $F(0, k) = 0$,
   $F(r, 0) = 0$, $F(r, 1) = 1$ ($r > 0$), $F(1, k) = k(k + 1)/2$, and $F(2, 2) = 9$ via
   `Combinatorics.folkmanTwoTwoLowerColoring` and case analysis on $\{1, \dots, 9\}$, with
   surjective separation witnesses.
4. **Hindman's sum-product conjecture**: Canonical (under standard Lean axioms) `Prop` formalization
   of Hindman's
   open sum-product conjecture (`Combinatorics.HindmanSumProdConjecture`) and its pair case
   (`Combinatorics.HindmanPairSumProdConjecture`) via `Combinatorics.HasMonoSumProd`, with `Fin r`
   and `ℕ+` equivalences, conditional reduction, and nontrivial sharpness witnesses.

## Main declarations

- `Combinatorics.HasMonoFiniteSums`, `Combinatorics.IsFolkmanRamsey`,
  `Combinatorics.multicolorFolkman`, `Combinatorics.folkmanNumber`: finite-sums Ramsey predicates
  and Folkman numbers.
- `Combinatorics.exists_mono_superincreasing_finiteSums`, `Combinatorics.exists_isFolkmanRamsey`,
  `Combinatorics.isFolkmanRamsey_multicolorFolkman`, `Combinatorics.isFolkmanRamsey_folkmanNumber`,
  `Combinatorics.multicolorFolkman_le_iff`, `Combinatorics.folkmanNumber_le_iff`,
  `Combinatorics.multicolorFolkman_mono`, `Combinatorics.folkmanNumber_mono_left`,
  `Combinatorics.folkmanNumber_mono_right`, `Combinatorics.exists_folkman_bound_fin`,
  `Combinatorics.exists_mono_finiteSums_nat`, `Combinatorics.exists_mono_finiteProds_nat`:
  superincreasing Folkman theorem, threshold API, and finitary/infinitary corollaries.
- `Combinatorics.folkmanNumber_zero_left`, `Combinatorics.folkmanNumber_zero_right`,
  `Combinatorics.folkmanNumber_one_right`, `Combinatorics.folkmanNumber_one_left`,
  `Combinatorics.folkmanTwoTwoLowerColoring`, `Combinatorics.folkmanNumber_two_two`: exact small
  Folkman numbers and separation witnesses.
- `Combinatorics.HasMonoSumProd`, `Combinatorics.hasMonoSumProd_pair_iff`,
  `Combinatorics.HindmanSumProdConjecture`, `Combinatorics.hindmanSumProdConjecture_iff_fin`,
  `Combinatorics.hindmanSumProdConjecture_iff_pnat`, `Combinatorics.HindmanPairSumProdConjecture`,
  `Combinatorics.hindmanPairSumProdConjecture_of_hindmanSumProdConjecture`,
  `Combinatorics.hasMonoSumProd_zero_const`, `Combinatorics.twoAdicParityColoring`,
  `Combinatorics.not_hasMonoSumProd_twoAdicParityColoring_two_two`: Hindman's sum-product
  conjecture, equivalences, conditional implication, and sharpness witnesses.

## References

* Labib Haddad, *A combinatorial theorem of Schur implies infinitude of primes*,
  arXiv:2106.03550 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

private lemma finset_fin2_eq_cases {s : Finset (Fin 2)} (hs : s.Nonempty) :
    s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · right; right; ext ⟨_ | _ | _, _⟩ <;> [simp [h0]; simp [h1]; omega]
  · left; ext ⟨_ | _ | _, _⟩ <;> [simp [h0]; simp [h1]; omega]
  · right; left; ext ⟨_ | _ | _, _⟩ <;> [simp [h0]; simp [h1]; omega]
  · obtain ⟨⟨_ | _ | _, _⟩, hj⟩ := hs <;> [exact absurd hj h0; exact absurd hj h1; omega]

/-! ### 1. Monochromatic finite sums and Folkman numbers -/

section FolkmanDefinitions

variable {κ κ' : Type*}

/-- A coloring `c : ℕ → κ` admits monochromatic `k`-term finite sums in color `i` bounded by `N`
if there exists a strictly increasing tuple `x : Fin k → ℕ` of positive integers whose nonempty
subset sums all lie in `{1, ..., N}` and receive color `i`. -/
def HasMonoFiniteSums (N : ℕ) (c : ℕ → κ) (i : κ) (k : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ j, 0 < x j) ∧ StrictMono x ∧
    ∀ s : Finset (Fin k), s.Nonempty → ∑ j ∈ s, x j ≤ N ∧ c (∑ j ∈ s, x j) = i

/-- Definitional equality for `Combinatorics.HasMonoFiniteSums`. -/
theorem hasMonoFiniteSums_def (N : ℕ) (c : ℕ → κ) (i : κ) (k : ℕ) :
    HasMonoFiniteSums N c i k =
      (∃ x : Fin k → ℕ, (∀ j, 0 < x j) ∧ StrictMono x ∧
        ∀ s : Finset (Fin k), s.Nonempty → ∑ j ∈ s, x j ≤ N ∧ c (∑ j ∈ s, x j) = i) := rfl

/-- Unfolding equivalence for `Combinatorics.HasMonoFiniteSums`. -/
@[simp, grind =] theorem hasMonoFiniteSums_iff {N : ℕ} {c : ℕ → κ} {i : κ} {k : ℕ} :
    HasMonoFiniteSums N c i k ↔
      ∃ x : Fin k → ℕ, (∀ j, 0 < x j) ∧ StrictMono x ∧
        ∀ s : Finset (Fin k), s.Nonempty → ∑ j ∈ s, x j ≤ N ∧ c (∑ j ∈ s, x j) = i := Iff.rfl

/-- Increasing the upper bound `N` preserves `Combinatorics.HasMonoFiniteSums`. -/
theorem HasMonoFiniteSums.mono_bound {M N : ℕ} {c : ℕ → κ} {i : κ} {k : ℕ} (hMN : M ≤ N)
    (h : HasMonoFiniteSums M c i k) : HasMonoFiniteSums N c i k := by
  rcases h with ⟨x, hpos, hmono, hsum⟩
  exact ⟨x, hpos, hmono, fun s hs ↦ ⟨le_trans (hsum s hs).1 hMN, (hsum s hs).2⟩⟩

/-- Decreasing the tuple length `k` preserves `Combinatorics.HasMonoFiniteSums`. -/
theorem HasMonoFiniteSums.mono_length {N : ℕ} {c : ℕ → κ} {i : κ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasMonoFiniteSums N c i k₂) : HasMonoFiniteSums N c i k₁ := by
  rcases h with ⟨x, hpos, hmono, hsum⟩
  refine ⟨fun j ↦ x (Fin.castLE hk j), fun j ↦ hpos _, fun _ _ hlt ↦ hmono hlt, fun s hs ↦ ?_⟩
  simpa [Finset.sum_map] using hsum (s.map (Fin.castLEEmb hk)) (Finset.Nonempty.map hs)

/-- The empty tuple vacuously witnesses `Combinatorics.HasMonoFiniteSums` for `k = 0`. -/
theorem HasMonoFiniteSums.of_zero (N : ℕ) (c : ℕ → κ) (i : κ) : HasMonoFiniteSums N c i 0 :=
  ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun _ ⟨j, _⟩ ↦ Fin.elim0 j⟩

/-- Any positive integer `m ≤ N` witnesses `Combinatorics.HasMonoFiniteSums` for `k = 1`. -/
theorem HasMonoFiniteSums.of_one {N : ℕ} {c : ℕ → κ} {m : ℕ} (hm0 : 0 < m) (hmN : m ≤ N) :
    HasMonoFiniteSums N c (c m) 1 := by
  refine ⟨fun _ ↦ m, fun _ ↦ hm0, fun j₁ j₂ hlt ↦ absurd (Subsingleton.elim j₁ j₂) hlt.ne,
    fun s hs ↦ ?_⟩
  have hs_eq : s = {0} := by
    ext j
    obtain ⟨j₀, hj₀⟩ := hs
    have h0 : (0 : Fin 1) ∈ s := Subsingleton.elim j₀ 0 ▸ hj₀
    rw [Subsingleton.elim j 0]
    simp [h0]
  simpa [hs_eq] using hmN

/-- Pushforward of `Combinatorics.HasMonoFiniteSums` along a palette map `f : κ → κ'`. -/
theorem HasMonoFiniteSums.map_color {N : ℕ} {c : ℕ → κ} {i : κ} {k : ℕ} (f : κ → κ')
    (h : HasMonoFiniteSums N c i k) : HasMonoFiniteSums N (f ∘ c) (f i) k := by
  rcases h with ⟨x, hpos, hmono, hsum⟩
  exact ⟨x, hpos, hmono, fun s hs ↦ ⟨(hsum s hs).1, congrArg f (hsum s hs).2⟩⟩

/-- Palette-equivalence invariance of `Combinatorics.HasMonoFiniteSums`. -/
theorem hasMonoFiniteSums_comp_equiv (e : κ ≃ κ') {N : ℕ} {c : ℕ → κ} {i : κ} {k : ℕ} :
    HasMonoFiniteSums N (e ∘ c) (e i) k ↔ HasMonoFiniteSums N c i k :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm, fun h ↦ h.map_color e⟩

/-- Pair characterization of `Combinatorics.HasMonoFiniteSums` at length `k = 2`: distinct
positive integers `a < b` with `a + b ≤ N` and `c a = c b = c (a + b) = i`. -/
theorem hasMonoFiniteSums_two_iff {N : ℕ} {c : ℕ → κ} {i : κ} :
    HasMonoFiniteSums N c i 2 ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b ≤ N ∧ c a = i ∧ c b = i ∧ c (a + b) = i := by
  constructor
  · rintro ⟨x, hpos, hmono, hsum⟩
    have h0 := hsum {0} (Finset.singleton_nonempty 0)
    have h1 := hsum {1} (Finset.singleton_nonempty 1)
    have h01 := hsum {0, 1} (by simp)
    simp only [Finset.sum_singleton] at h0 h1
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact ⟨x 0, x 1, hpos 0, hmono (by decide : (0 : Fin 2) < 1), h01.1, h0.2, h1.2, h01.2⟩
  · rintro ⟨a, b, ha, hab, hsumN, hca, hcb, hcab⟩
    let x : Fin 2 → ℕ := fun j ↦ if j = 0 then a else b
    refine ⟨x, ?_, ?_, fun s hs ↦ ?_⟩
    · rintro ⟨_ | _ | _, _⟩ <;> simp [x] <;> omega
    · rintro ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ hlt <;> simp [x] at hlt ⊢ <;> omega
    · rcases finset_fin2_eq_cases hs with rfl | rfl | rfl
      · exact ⟨by simp [x]; omega, by simpa [x] using hca⟩
      · exact ⟨by simp [x]; omega, by simpa [x] using hcb⟩
      · rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        simpa [x] using And.intro hsumN hcab

/-- The natural number `N` is *Folkman-Ramsey* for the target-length family `k : κ → ℕ` if every
coloring `c : ℕ → κ` admits monochromatic `k i`-term finite sums bounded by `N` in some color
`i : κ`. -/
def IsFolkmanRamsey (N : ℕ) (k : κ → ℕ) : Prop :=
  ∀ c : ℕ → κ, ∃ i : κ, HasMonoFiniteSums N c i (k i)

/-- Definitional equality for `Combinatorics.IsFolkmanRamsey`. -/
theorem isFolkmanRamsey_def (N : ℕ) (k : κ → ℕ) :
    IsFolkmanRamsey N k = ∀ c : ℕ → κ, ∃ i : κ, HasMonoFiniteSums N c i (k i) := rfl

/-- Unfolding equivalence for `Combinatorics.IsFolkmanRamsey`. -/
@[simp, grind =] theorem isFolkmanRamsey_iff {N : ℕ} {k : κ → ℕ} :
    IsFolkmanRamsey N k ↔ ∀ c : ℕ → κ, ∃ i : κ, HasMonoFiniteSums N c i (k i) := Iff.rfl

/-- Negation characterization of `Combinatorics.IsFolkmanRamsey`. -/
theorem not_isFolkmanRamsey_iff {N : ℕ} {k : κ → ℕ} :
    ¬ IsFolkmanRamsey N k ↔ ∃ c : ℕ → κ, ∀ i : κ, ¬ HasMonoFiniteSums N c i (k i) := by
  rw [isFolkmanRamsey_iff]; push Not; rfl

/-- Upward persistence of `Combinatorics.IsFolkmanRamsey` in the ambient upper bound `N`. -/
theorem IsFolkmanRamsey.mono_left {M N : ℕ} {k : κ → ℕ} (hMN : M ≤ N)
    (hM : IsFolkmanRamsey M k) : IsFolkmanRamsey N k := fun c ↦
  let ⟨i, hi⟩ := hM c; ⟨i, hi.mono_bound hMN⟩

/-- Downward persistence of `Combinatorics.IsFolkmanRamsey` under decreasing target lengths. -/
theorem IsFolkmanRamsey.mono_length {N : ℕ} {k₁ k₂ : κ → ℕ} (hk : ∀ i, k₁ i ≤ k₂ i)
    (h : IsFolkmanRamsey N k₂) : IsFolkmanRamsey N k₁ := fun c ↦
  let ⟨i, hi⟩ := h c; ⟨i, hi.mono_length (hk i)⟩

/-- Palette-equivalence invariance of `Combinatorics.IsFolkmanRamsey`. -/
theorem isFolkmanRamsey_comp_equiv (e : κ ≃ κ') {N : ℕ} {k : κ' → ℕ} :
    IsFolkmanRamsey N (k ∘ e) ↔ IsFolkmanRamsey N k := by
  constructor
  · intro h c
    obtain ⟨i, hi⟩ := h (e.symm ∘ c)
    have hc : e ∘ (e.symm ∘ c) = c := by ext n; simp
    exact ⟨e i, by simpa [hc] using hi.map_color e⟩
  · intro h c
    obtain ⟨i', hi'⟩ := h (e ∘ c)
    have hc : e.symm ∘ (e ∘ c) = c := by ext n; simp
    exact ⟨e.symm i', by simpa [hc, Function.comp_apply] using hi'.map_color e.symm⟩

/-- The *multicolor Folkman number* `F((kᵢ))` for a target-length family `k : κ → ℕ`, defined as
the least `N : ℕ` that is Folkman-Ramsey for `k`. -/
noncomputable def multicolorFolkman (k : κ → ℕ) : ℕ :=
  sInf {N : ℕ | IsFolkmanRamsey N k}

/-- Definitional equality for `Combinatorics.multicolorFolkman`. -/
theorem multicolorFolkman_def (k : κ → ℕ) :
    multicolorFolkman k = sInf {N : ℕ | IsFolkmanRamsey N k} := rfl

/-- The *symmetric `r`-color Folkman number* `F(r, k)`, defined as the multicolor Folkman number
over `Fin r` with constant target length `k`. -/
noncomputable def folkmanNumber (r k : ℕ) : ℕ :=
  multicolorFolkman (fun _ : Fin r ↦ k)

/-- Definitional equality for `Combinatorics.folkmanNumber`. -/
theorem folkmanNumber_def (r k : ℕ) :
    folkmanNumber r k = multicolorFolkman (fun _ : Fin r ↦ k) := rfl

end FolkmanDefinitions

/-! ### 2. Superincreasing multicolor Folkman theorem and threshold API -/

section SuperincreasingFolkman

variable {κ κ' : Type*}

private def HasMonoSuperincreasing (N : ℕ) (c : ℕ → κ) (i : κ) (m : ℕ) : Prop :=
  ∃ x : Fin m → ℕ, (∀ j, 0 < x j) ∧ (∀ j, ∑ r ∈ Finset.Iio j, x r < x j) ∧
    ∀ s : Finset (Fin m), s.Nonempty → ∑ j ∈ s, x j ≤ N ∧ c (∑ j ∈ s, x j) = i

private lemma strictMono_of_superincreasing {m : ℕ} {x : Fin m → ℕ}
    (hsuper : ∀ j, ∑ r ∈ Finset.Iio j, x r < x j) : StrictMono x := fun _ j₂ hlt ↦
  lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iio.mpr hlt))
    (hsuper j₂)

private lemma filter_map_castSuccEmb {m : ℕ} (s : Finset (Fin (m + 1)))
    (hlast : Fin.last m ∉ s) :
    (Finset.univ.filter fun r : Fin m ↦ r.castSucc ∈ s).map Fin.castSuccEmb = s := by
  ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine Fin.lastCases ⟨?_, fun h ↦ absurd h hlast⟩ (fun r' ↦ ?_) r
  · rintro ⟨q, _, hq⟩; exact absurd hq (Fin.castSucc_ne_last q)
  · exact ⟨fun ⟨q, hq, hqr⟩ ↦ Fin.castSucc_injective m hqr ▸ hq, fun hr ↦ ⟨r', hr, rfl⟩⟩

private lemma hasMonoSuperincreasing_scale {M W d : ℕ} {c : ℕ → κ} {i : κ} {m : ℕ}
    (hd : 0 < d) (hMW : M * d ≤ W)
    (h : HasMonoSuperincreasing M (fun s ↦ c (s * d)) i m) :
    HasMonoSuperincreasing W c i m := by
  rcases h with ⟨u, hpos, hsuper, hsum⟩
  refine ⟨fun j ↦ u j * d, fun j ↦ Nat.mul_pos (hpos j) hd, fun j ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← Finset.sum_mul]; exact Nat.mul_lt_mul_of_pos_right (hsuper j) hd
  · rw [← Finset.sum_mul]
    obtain ⟨hle, hcol⟩ := hsum s hs
    exact ⟨le_trans (Nat.mul_le_mul_right d hle) hMW, hcol⟩

private lemma hasMonoSuperincreasing_snoc {M W a d : ℕ} {c : ℕ → κ} {i : κ} {m : ℕ}
    (ha : 1 ≤ a) (hd : 0 < d) (hMW : M * d ≤ W)
    (hprog : ∀ t : ℕ, t ≤ M → a + (M + t) * d ≤ W ∧ c (a + (M + t) * d) = i)
    (h : HasMonoSuperincreasing M (fun s ↦ c (s * d)) i m) :
    HasMonoSuperincreasing W c i (m + 1) := by
  rcases h with ⟨u, hpos, hsuper, hsum⟩
  let x : Fin (m + 1) → ℕ := Fin.snoc (fun j : Fin m ↦ u j * d) (a + M * d)
  have hcast_sum : ∀ t : Finset (Fin m), ∑ r ∈ t.map Fin.castSuccEmb, x r = (∑ r ∈ t, u r) * d :=
    fun t ↦ by rw [Finset.sum_map, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by simp [x]
  have hsum_le_M : ∀ s' : Finset (Fin m), ∑ j ∈ s', u j ≤ M := fun s' ↦ by
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simp
    · exact (hsum s' hs').1
  refine ⟨x, fun j ↦ ?_, fun j ↦ ?_, fun s hs ↦ ?_⟩
  · refine Fin.lastCases (by simp only [x, Fin.snoc_last]; omega)
      (fun j' ↦ by simp only [x, Fin.snoc_castSucc]; exact Nat.mul_pos (hpos j') hd) j
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hIio : Finset.univ.map Fin.castSuccEmb = Finset.Iio (Fin.last m) := by
        have h := filter_map_castSuccEmb (Finset.Iio (Fin.last m)) (by simp)
        simpa only [Finset.mem_Iio, Fin.castSucc_lt_last, Finset.filter_true] using h
      rw [← hIio, hcast_sum]
      simp only [x, Fin.snoc_last]
      have hle : (∑ r : Fin m, u r) * d ≤ M * d := Nat.mul_le_mul_right d (hsum_le_M Finset.univ)
      omega
    · have hIio : (Finset.Iio j').map Fin.castSuccEmb = Finset.Iio j'.castSucc := by
        have hnot : Fin.last m ∉ Finset.Iio j'.castSucc := by
          simp [not_lt_of_ge (Fin.le_last _)]
        have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.castSucc ∈ Finset.Iio j'.castSucc) =
            Finset.Iio j' := by ext r; simp
        rw [← hfilt]
        exact filter_map_castSuccEmb (Finset.Iio j'.castSucc) hnot
      rw [← hIio, hcast_sum]
      simp only [x, Fin.snoc_castSucc]
      exact Nat.mul_lt_mul_of_pos_right (hsuper j') hd
  · classical
    let s' : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ r.castSucc ∈ s
    by_cases hlast : Fin.last m ∈ s
    · have herase : s'.map Fin.castSuccEmb = s.erase (Fin.last m) := by
        have hfilt :
            (Finset.univ.filter fun r : Fin m ↦ r.castSucc ∈ s.erase (Fin.last m)) = s' := by
          ext r; simp [s', Fin.castSucc_ne_last]
        rw [← hfilt]
        exact filter_map_castSuccEmb (s.erase (Fin.last m)) (Finset.notMem_erase _ _)
      have hsum_eq : ∑ r ∈ s, x r = a + (M + ∑ r ∈ s', u r) * d := by
        rw [← Finset.add_sum_erase s x hlast, ← herase, hcast_sum]
        simp only [x, Fin.snoc_last]
        rw [Nat.add_mul, Nat.add_assoc]
      rw [hsum_eq]
      exact hprog (∑ r ∈ s', u r) (hsum_le_M s')
    · have hs_eq : s'.map Fin.castSuccEmb = s := filter_map_castSuccEmb s hlast
      have hs'_ne : s'.Nonempty := by
        obtain ⟨r, hr⟩ := hs
        rw [← hs_eq, Finset.mem_map] at hr
        obtain ⟨q, hq, _⟩ := hr
        exact ⟨q, hq⟩
      rw [← hs_eq, hcast_sum]
      obtain ⟨hle, hcol⟩ := hsum s' hs'_ne
      exact ⟨le_trans (Nat.mul_le_mul_right d hle) hMW, hcol⟩

private lemma exists_mono_superincreasing_aux [Fintype κ] :
    ∀ S : ℕ, ∀ k : κ → ℕ, (∑ i : κ, k i) = S →
      ∃ N : ℕ, ∀ c : ℕ → κ, ∃ i : κ, HasMonoSuperincreasing N c i (k i) := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro k hkS
    by_cases hemp : IsEmpty κ
    · exact ⟨0, fun c ↦ hemp.elim (c 0)⟩
    · by_cases hzero : ∃ i₀ : κ, k i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        refine ⟨0, fun _ ↦ ⟨i₀, ?_⟩⟩
        rw [hi₀]
        exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun _ ⟨j, _⟩ ↦ Fin.elim0 j⟩
      · push Not at hemp hzero
        have hk_pos : ∀ i : κ, 1 ≤ k i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
        have hlt : ∀ i : κ, (∑ j : κ, Function.update k i (k i - 1) j) < S := by
          intro i
          have hsum_upd : (∑ j : κ, Function.update k i (k i - 1) j) + k i =
              (∑ j : κ, k j) + (k i - 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ k (Finset.mem_univ i)]
            have herase : ∑ j ∈ Finset.univ.erase i, Function.update k i (k i - 1) j =
                ∑ j ∈ Finset.univ.erase i, k j :=
              Finset.sum_congr rfl fun j hj ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hj) _ k
            rw [Function.update_self, herase]; omega
          have := hk_pos i; omega
        choose bound hbound using fun i : κ ↦
          ih (∑ j : κ, Function.update k i (k i - 1) j) (hlt i)
            (Function.update k i (k i - 1)) rfl
        let M : ℕ := max 1 (Finset.univ.sup bound)
        have hbound_le : ∀ i : κ, bound i ≤ M := fun i ↦
          le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
        obtain ⟨W, hW⟩ := Nat.exists_isArithProgRamsey (fun _ : κ ↦ 2 * M + 1)
        refine ⟨W, fun c ↦ ?_⟩
        obtain ⟨i₀, a, d, ha, hd, hprog⟩ :=
          Nat.isArithProgRamsey_iff_iccOne.mp hW (fun y ↦ c y.val)
        obtain ⟨hlast_mem, _⟩ := hprog (2 * M) (by omega)
        have hMW : M * d ≤ W := by
          have h2 : M * d ≤ 2 * M * d := Nat.mul_le_mul_right d (by omega); omega
        have hprog_shift : ∀ t : ℕ, t ≤ M → a + (M + t) * d ≤ W ∧ c (a + (M + t) * d) = i₀ := by
          intro t ht; obtain ⟨hmem, hcol⟩ := hprog (M + t) (by omega); exact ⟨hmem.2, hcol⟩
        obtain ⟨j, hj⟩ := hbound i₀ (fun s ↦ c (s * d))
        have hjM : HasMonoSuperincreasing M (fun s ↦ c (s * d)) j
            (Function.update k i₀ (k i₀ - 1) j) := by
          rcases hj with ⟨u, hpos, hsuper, hsum⟩
          exact ⟨u, hpos, hsuper,
            fun s hs ↦ ⟨le_trans (hsum s hs).1 (hbound_le i₀), (hsum s hs).2⟩⟩
        by_cases hji : j = i₀
        · subst hji
          have hsucc : Function.update k j (k j - 1) j + 1 = k j := by
            rw [Function.update_self]; have := hk_pos j; omega
          exact ⟨j, hsucc ▸ hasMonoSuperincreasing_snoc ha hd hMW hprog_shift hjM⟩
        · have heq : Function.update k i₀ (k i₀ - 1) j = k j := Function.update_of_ne hji _ k
          exact ⟨j, heq ▸ hasMonoSuperincreasing_scale hd hMW hjM⟩

/-- **Stronger superincreasing multicolor Folkman theorem**: for every finite color type `κ` and
target-length family `k : κ → ℕ`, there exists `N : ℕ` such that every coloring `c : ℕ → κ` admits
a color `i : κ` and a superincreasing positive tuple `x : Fin (k i) → ℕ` (each term strictly
exceeds the sum of all earlier terms) whose nonempty subset sums all lie in `{1, ..., N}` and
receive color `i`. -/
theorem exists_mono_superincreasing_finiteSums [Finite κ] (k : κ → ℕ) :
    ∃ N : ℕ, ∀ c : ℕ → κ, ∃ (i : κ) (x : Fin (k i) → ℕ),
      (∀ j, 0 < x j) ∧
      (∀ j, ∑ r ∈ Finset.Iio j, x r < x j) ∧
      ∀ s : Finset (Fin (k i)), s.Nonempty → ∑ j ∈ s, x j ≤ N ∧ c (∑ j ∈ s, x j) = i := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  exact exists_mono_superincreasing_aux (∑ i : κ, k i) k rfl

/-- **Finitary multicolor Folkman's theorem**: for every finite color type `κ` and target-length
family `k : κ → ℕ`, there exists `N : ℕ` that is Folkman-Ramsey for `k`. -/
theorem exists_isFolkmanRamsey [Finite κ] (k : κ → ℕ) : ∃ N : ℕ, IsFolkmanRamsey N k := by
  obtain ⟨N, hN⟩ := exists_mono_superincreasing_finiteSums k
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨i, x, hpos, hsuper, hsum⟩ := hN c
  exact ⟨i, x, hpos, strictMono_of_superincreasing hsuper, hsum⟩

/-- Attainment of the multicolor Folkman threshold: `Combinatorics.multicolorFolkman k` is itself
Folkman-Ramsey for `k`. -/
theorem isFolkmanRamsey_multicolorFolkman [Finite κ] (k : κ → ℕ) :
    IsFolkmanRamsey (multicolorFolkman k) k :=
  Nat.sInf_mem (s := {N : ℕ | IsFolkmanRamsey N k}) (exists_isFolkmanRamsey k)

/-- Attainment of the symmetric Folkman threshold: `Combinatorics.folkmanNumber r k` is
Folkman-Ramsey for `r` colors and uniform length `k`. -/
theorem isFolkmanRamsey_folkmanNumber (r k : ℕ) :
    IsFolkmanRamsey (folkmanNumber r k) (fun _ : Fin r ↦ k) :=
  isFolkmanRamsey_multicolorFolkman (fun _ : Fin r ↦ k)

/-- Every Folkman-Ramsey threshold upper-bounds `Combinatorics.multicolorFolkman`. -/
theorem multicolorFolkman_le {k : κ → ℕ} {N : ℕ} (h : IsFolkmanRamsey N k) :
    multicolorFolkman k ≤ N :=
  Nat.sInf_le h

/-- Threshold equivalence for multicolor Folkman numbers: `N` is Folkman-Ramsey for `k` if and
only if `Combinatorics.multicolorFolkman k ≤ N`. -/
@[simp, grind =] theorem multicolorFolkman_le_iff [Finite κ] {k : κ → ℕ} {N : ℕ} :
    multicolorFolkman k ≤ N ↔ IsFolkmanRamsey N k :=
  ⟨fun h ↦ (isFolkmanRamsey_multicolorFolkman k).mono_left h, multicolorFolkman_le⟩

/-- Strict lower-bound characterization for multicolor Folkman numbers. -/
theorem lt_multicolorFolkman_iff [Finite κ] {k : κ → ℕ} {N : ℕ} :
    N < multicolorFolkman k ↔ ¬ IsFolkmanRamsey N k := by
  rw [← not_le, multicolorFolkman_le_iff]

/-- Threshold equivalence for symmetric Folkman numbers. -/
@[simp, grind =] theorem folkmanNumber_le_iff {r k N : ℕ} :
    folkmanNumber r k ≤ N ↔ IsFolkmanRamsey N (fun _ : Fin r ↦ k) :=
  multicolorFolkman_le_iff

/-- Strict lower-bound characterization for symmetric Folkman numbers. -/
theorem lt_folkmanNumber_iff {r k N : ℕ} :
    N < folkmanNumber r k ↔ ¬ IsFolkmanRamsey N (fun _ : Fin r ↦ k) :=
  lt_multicolorFolkman_iff

/-- Reindexing the color palette by an equivalence preserves `Combinatorics.multicolorFolkman`. -/
theorem multicolorFolkman_comp_equiv (e : κ ≃ κ') (k : κ' → ℕ) :
    multicolorFolkman (k ∘ e) = multicolorFolkman k := by
  have hset : {N : ℕ | IsFolkmanRamsey N (k ∘ e)} = {N : ℕ | IsFolkmanRamsey N k} :=
    Set.ext fun _ ↦ isFolkmanRamsey_comp_equiv e
  rw [multicolorFolkman_def, multicolorFolkman_def, hset]

/-- Pointwise monotonicity of `Combinatorics.multicolorFolkman` in the target lengths. -/
theorem multicolorFolkman_mono [Finite κ] {k m : κ → ℕ} (hkm : ∀ i, k i ≤ m i) :
    multicolorFolkman k ≤ multicolorFolkman m :=
  multicolorFolkman_le ((isFolkmanRamsey_multicolorFolkman m).mono_length hkm)

/-- Monotonicity of `Combinatorics.folkmanNumber r k` in the target length `k`. -/
theorem folkmanNumber_mono_right (r : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    folkmanNumber r k ≤ folkmanNumber r k' :=
  multicolorFolkman_mono fun _ ↦ hk

/-- Monotonicity of `Combinatorics.folkmanNumber r k` in the number of colors `r`. -/
theorem folkmanNumber_mono_left {r r' : ℕ} (hrr' : r ≤ r') (k : ℕ) :
    folkmanNumber r k ≤ folkmanNumber r' k := by
  rw [folkmanNumber_le_iff]
  intro c
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 (c 0)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨⟨0, hr⟩, HasMonoFiniteSums.of_zero _ _ _⟩
    · obtain ⟨i', x, hpos, hmono, hsum⟩ :=
        isFolkmanRamsey_folkmanNumber r' k (fun n ↦ Fin.castLE hrr' (c n))
      have h0 := hsum {⟨0, hk⟩} (Finset.singleton_nonempty _)
      simp only [Finset.sum_singleton] at h0
      refine ⟨c (x ⟨0, hk⟩), x, hpos, hmono, fun s hs ↦ ?_⟩
      obtain ⟨hle, hcol⟩ := hsum s hs
      exact ⟨hle, Fin.castLE_injective hrr' (hcol.trans h0.2.symm)⟩

/-- Positive finitary Folkman bound: for every finite color type `κ` and `k : ℕ`, there exists
`N > 0` such that every coloring `c : ℕ → κ` admits a monochromatic strictly increasing positive
`k`-tuple whose nonempty subset sums all lie in `{1, ..., N}`. -/
theorem exists_folkman_bound_fin [Finite κ] (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → κ, ∃ (col : κ) (x : Fin k → ℕ),
      (∀ j, 0 < x j) ∧ StrictMono x ∧
      ∀ s : Finset (Fin k), s.Nonempty → ∑ j ∈ s, x j ≤ N ∧ c (∑ j ∈ s, x j) = col := by
  let N : ℕ := max 1 (multicolorFolkman (fun _ : κ ↦ k))
  refine ⟨N, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun c ↦ ?_⟩
  exact (isFolkmanRamsey_multicolorFolkman (fun _ : κ ↦ k)).mono_left (le_max_right _ _) c

/-- Infinitary Folkman's theorem on `ℕ`: every finite coloring `c : ℕ → κ` admits, for every
`k : ℕ`, a strictly increasing positive `k`-tuple whose nonempty subset sums are monochromatic. -/
theorem exists_mono_finiteSums_nat [Finite κ] (c : ℕ → κ) (k : ℕ) :
    ∃ (col : κ) (x : Fin k → ℕ), (∀ j, 0 < x j) ∧ StrictMono x ∧
      ∀ s : Finset (Fin k), s.Nonempty → c (∑ j ∈ s, x j) = col := by
  obtain ⟨_, _, hN⟩ := exists_folkman_bound_fin (κ := κ) k
  obtain ⟨col, x, hpos, hmono, hsum⟩ := hN c
  exact ⟨col, x, hpos, hmono, fun s hs ↦ (hsum s hs).2⟩

/-- Multiplicative Folkman's theorem on `ℕ`: every finite coloring `c : ℕ → κ` admits, for every
`k : ℕ`, a strictly increasing positive `k`-tuple whose nonempty subset products are monochromatic,
obtained by lifting `Combinatorics.exists_mono_finiteSums_nat` along `n ↦ 2 ^ n`. -/
theorem exists_mono_finiteProds_nat [Finite κ] (c : ℕ → κ) (k : ℕ) :
    ∃ (col : κ) (x : Fin k → ℕ), (∀ j, 0 < x j) ∧ StrictMono x ∧
      ∀ s : Finset (Fin k), s.Nonempty → c (∏ j ∈ s, x j) = col := by
  obtain ⟨col, a, _, hmono, hsum⟩ := exists_mono_finiteSums_nat (fun n ↦ c (2 ^ n)) k
  refine ⟨col, fun j ↦ 2 ^ a j, fun j ↦ Nat.pow_pos Nat.zero_lt_two,
    fun _ _ hlt ↦ Nat.pow_lt_pow_right Nat.one_lt_two (hmono hlt), fun s hs ↦ ?_⟩
  simpa only [Finset.prod_pow_eq_pow_sum] using hsum s hs

end SuperincreasingFolkman

/-! ### 3. Exact small Folkman numbers and separation witnesses -/

section SmallValues

/-- Exact evaluation `F(0, k) = 0` for the empty palette `Fin 0`. -/
@[simp] theorem folkmanNumber_zero_left (k : ℕ) : folkmanNumber 0 k = 0 :=
  Nat.eq_zero_of_le_zero (folkmanNumber_le_iff.mpr fun c ↦ Fin.elim0 (c 0))

/-- Exact evaluation `F(r, 0) = 0` for every number of colors `r : ℕ`. -/
@[simp] theorem folkmanNumber_zero_right (r : ℕ) : folkmanNumber r 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [folkmanNumber_le_iff]
  intro c
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 (c 0)
  · exact ⟨⟨0, hr⟩, HasMonoFiniteSums.of_zero 0 c ⟨0, hr⟩⟩

/-- Exact evaluation `F(r, 1) = 1` for every positive number of colors `0 < r`. -/
theorem folkmanNumber_one_right {r : ℕ} (hr : 0 < r) : folkmanNumber r 1 = 1 := by
  apply le_antisymm
  · rw [folkmanNumber_le_iff]
    exact fun c ↦ ⟨c 1, HasMonoFiniteSums.of_one Nat.zero_lt_one le_rfl⟩
  · by_contra! hlt
    have h0 : folkmanNumber r 1 ≤ 0 := by omega
    obtain ⟨_, x, hpos, _, hsum⟩ := folkmanNumber_le_iff.mp h0 (fun _ ↦ ⟨0, hr⟩)
    have hle := (hsum {0} (Finset.singleton_nonempty 0)).1
    simp only [Finset.sum_singleton] at hle
    have := hpos 0; omega

private lemma two_mul_sum_fin_succ (k : ℕ) :
    2 * (∑ j : Fin k, (j.val + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← Nat.add_mul, Nat.mul_comm]

private lemma id_succ_le_of_strictMono_pos {k : ℕ} {x : Fin k → ℕ}
    (hpos : ∀ j, 0 < x j) (hmono : StrictMono x) : ∀ j : Fin k, j.val + 1 ≤ x j := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact hpos ⟨0, hn⟩
  | succ n ih =>
    have hprev : n + 1 ≤ x ⟨n, Nat.lt_of_succ_lt hn⟩ := ih (Nat.lt_of_succ_lt hn)
    have hlt : x ⟨n, Nat.lt_of_succ_lt hn⟩ < x ⟨n + 1, hn⟩ :=
      hmono (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    dsimp only; omega

/-- Exact evaluation `F(1, k) = k * (k + 1) / 2` for one color and every target length `k : ℕ`. -/
@[simp] theorem folkmanNumber_one_left (k : ℕ) : folkmanNumber 1 k = k * (k + 1) / 2 := by
  have htri : ∑ j : Fin k, (j.val + 1) = k * (k + 1) / 2 := by
    have := two_mul_sum_fin_succ k; omega
  apply le_antisymm
  · rw [folkmanNumber_le_iff]
    intro c
    refine ⟨0, fun j ↦ j.val + 1, fun j ↦ Nat.succ_pos j.val, fun _ _ hlt ↦ by simpa using hlt,
      fun s _ ↦ ⟨htri ▸ Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _),
        Subsingleton.elim _ _⟩⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨_, x, hpos, hmono, hsum⟩ := isFolkmanRamsey_folkmanNumber 1 k (fun _ ↦ 0)
      have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have hle : ∑ j : Fin k, (j.val + 1) ≤ ∑ j : Fin k, x j :=
        Finset.sum_le_sum fun j _ ↦ id_succ_le_of_strictMono_pos hpos hmono j
      exact le_trans (htri ▸ hle) (hsum Finset.univ huniv).1

/-- Explicit extremal `2`-coloring of `ℕ` placing `{1, 2, 4, 8}` in color `0` and all other
integers (in particular `{3, 5, 6, 7}`) in color `1`, avoiding monochromatic `{a, b, a + b}`
with `1 ≤ a < b` and `a + b ≤ 8`. -/
def folkmanTwoTwoLowerColoring (n : ℕ) : Fin 2 :=
  if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 then 0 else 1

/-- Definitional formula for `Combinatorics.folkmanTwoTwoLowerColoring`. -/
theorem folkmanTwoTwoLowerColoring_def (n : ℕ) :
    folkmanTwoTwoLowerColoring n = if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 then 0 else 1 := rfl

/-- `Combinatorics.folkmanTwoTwoLowerColoring` avoids monochromatic `2`-term finite sums bounded
by `8`. -/
theorem not_hasMonoFiniteSums_folkmanTwoTwoLowerColoring (i : Fin 2) :
    ¬ HasMonoFiniteSums 8 folkmanTwoTwoLowerColoring i 2 := by
  rw [hasMonoFiniteSums_two_iff]
  rintro ⟨a, b, ha, hab, hsum, hca, hcb, hcab⟩
  rcases i with ⟨_ | _ | _, _⟩ <;>
    simp only [folkmanTwoTwoLowerColoring] at hca hcb hcab <;>
    split_ifs at hca hcb hcab <;> omega

/-- `8` is not Folkman-Ramsey for `2` colors and target length `2` (`F(2, 2) > 8`). -/
theorem not_isFolkmanRamsey_eight_two_two : ¬ IsFolkmanRamsey 8 (fun _ : Fin 2 ↦ 2) :=
  not_isFolkmanRamsey_iff.mpr
    ⟨folkmanTwoTwoLowerColoring, not_hasMonoFiniteSums_folkmanTwoTwoLowerColoring⟩

private lemma hasMonoFiniteSums_nine_of_pair {c : ℕ → Fin 2} (i : Fin 2) (a b : ℕ)
    (ha : 0 < a := by omega) (hab : a < b := by omega) (hsum : a + b ≤ 9 := by omega)
    (hca : c a = i) (hcb : c b = i) (hcab : c (a + b) = i) :
    ∃ j : Fin 2, HasMonoFiniteSums 9 c j 2 :=
  ⟨i, hasMonoFiniteSums_two_iff.mpr ⟨a, b, ha, hab, hsum, hca, hcb, hcab⟩⟩

private lemma exists_monoFiniteSums_nine_of_one_zero {c : ℕ → Fin 2} (hc1 : c 1 = 0) :
    ∃ i : Fin 2, HasMonoFiniteSums 9 c i 2 := by
  obtain hc2 | hc2 : c 2 = 0 ∨ c 2 = 1 := by omega
  · obtain hc3 | hc3 : c 3 = 0 ∨ c 3 = 1 := by omega
    · exact hasMonoFiniteSums_nine_of_pair 0 1 2 (hca := hc1) (hcb := hc2) (hcab := hc3)
    · obtain hc4 | hc4 : c 4 = 0 ∨ c 4 = 1 := by omega
      · obtain hc5 | hc5 : c 5 = 0 ∨ c 5 = 1 := by omega
        · exact hasMonoFiniteSums_nine_of_pair 0 1 4 (hca := hc1) (hcb := hc4) (hcab := hc5)
        · obtain hc8 | hc8 : c 8 = 0 ∨ c 8 = 1 := by omega
          · obtain hc6 | hc6 : c 6 = 0 ∨ c 6 = 1 := by omega
            · exact hasMonoFiniteSums_nine_of_pair 0 2 4 (hca := hc2) (hcb := hc4) (hcab := hc6)
            · obtain hc9 | hc9 : c 9 = 0 ∨ c 9 = 1 := by omega
              · exact hasMonoFiniteSums_nine_of_pair 0 1 8 (hca := hc1) (hcb := hc8) (hcab := hc9)
              · exact hasMonoFiniteSums_nine_of_pair 1 3 6 (hca := hc3) (hcb := hc6) (hcab := hc9)
          · exact hasMonoFiniteSums_nine_of_pair 1 3 5 (hca := hc3) (hcb := hc5) (hcab := hc8)
      · obtain hc7 | hc7 : c 7 = 0 ∨ c 7 = 1 := by omega
        · obtain hc8 | hc8 : c 8 = 0 ∨ c 8 = 1 := by omega
          · exact hasMonoFiniteSums_nine_of_pair 0 1 7 (hca := hc1) (hcb := hc7) (hcab := hc8)
          · obtain hc9 | hc9 : c 9 = 0 ∨ c 9 = 1 := by omega
            · exact hasMonoFiniteSums_nine_of_pair 0 2 7 (hca := hc2) (hcb := hc7) (hcab := hc9)
            · obtain hc5 | hc5 : c 5 = 0 ∨ c 5 = 1 := by omega
              · obtain hc6 | hc6 : c 6 = 0 ∨ c 6 = 1 := by omega
                · exact hasMonoFiniteSums_nine_of_pair 0 1 5 (hca := hc1) (hcb := hc5) (hcab := hc6)
                · exact hasMonoFiniteSums_nine_of_pair 1 3 6 (hca := hc3) (hcb := hc6) (hcab := hc9)
              · exact hasMonoFiniteSums_nine_of_pair 1 4 5 (hca := hc4) (hcb := hc5) (hcab := hc9)
        · exact hasMonoFiniteSums_nine_of_pair 1 3 4 (hca := hc3) (hcb := hc4) (hcab := hc7)
  · obtain hc3 | hc3 : c 3 = 0 ∨ c 3 = 1 := by omega
    · obtain hc4 | hc4 : c 4 = 0 ∨ c 4 = 1 := by omega
      · exact hasMonoFiniteSums_nine_of_pair 0 1 3 (hca := hc1) (hcb := hc3) (hcab := hc4)
      · obtain hc6 | hc6 : c 6 = 0 ∨ c 6 = 1 := by omega
        · obtain hc7 | hc7 : c 7 = 0 ∨ c 7 = 1 := by omega
          · exact hasMonoFiniteSums_nine_of_pair 0 1 6 (hca := hc1) (hcb := hc6) (hcab := hc7)
          · obtain hc9 | hc9 : c 9 = 0 ∨ c 9 = 1 := by omega
            · exact hasMonoFiniteSums_nine_of_pair 0 3 6 (hca := hc3) (hcb := hc6) (hcab := hc9)
            · exact hasMonoFiniteSums_nine_of_pair 1 2 7 (hca := hc2) (hcb := hc7) (hcab := hc9)
        · exact hasMonoFiniteSums_nine_of_pair 1 2 4 (hca := hc2) (hcb := hc4) (hcab := hc6)
    · obtain hc5 | hc5 : c 5 = 0 ∨ c 5 = 1 := by omega
      · obtain hc6 | hc6 : c 6 = 0 ∨ c 6 = 1 := by omega
        · exact hasMonoFiniteSums_nine_of_pair 0 1 5 (hca := hc1) (hcb := hc5) (hcab := hc6)
        · obtain hc8 | hc8 : c 8 = 0 ∨ c 8 = 1 := by omega
          · obtain hc9 | hc9 : c 9 = 0 ∨ c 9 = 1 := by omega
            · exact hasMonoFiniteSums_nine_of_pair 0 1 8 (hca := hc1) (hcb := hc8) (hcab := hc9)
            · exact hasMonoFiniteSums_nine_of_pair 1 3 6 (hca := hc3) (hcb := hc6) (hcab := hc9)
          · exact hasMonoFiniteSums_nine_of_pair 1 2 6 (hca := hc2) (hcb := hc6) (hcab := hc8)
      · exact hasMonoFiniteSums_nine_of_pair 1 2 3 (hca := hc2) (hcb := hc3) (hcab := hc5)

/-- Every `2`-coloring of `ℕ` admits a monochromatic `2`-term finite-sum configuration
`{a, b, a + b}` inside `{1, ..., 9}` with `1 ≤ a < b`. -/
theorem isFolkmanRamsey_nine_two_two : IsFolkmanRamsey 9 (fun _ : Fin 2 ↦ 2) := by
  intro c
  obtain hc1 | hc1 : c 1 = 0 ∨ c 1 = 1 := by omega
  · exact exists_monoFiniteSums_nine_of_one_zero hc1
  · let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hswap1 : (swap01 ∘ c) 1 = 0 := by simp [swap01, hc1]
    obtain ⟨i, hi⟩ := exists_monoFiniteSums_nine_of_one_zero hswap1
    have hc : swap01.symm ∘ (swap01 ∘ c) = c := by ext n; simp
    exact ⟨swap01.symm i, by simpa [hc] using hi.map_color swap01.symm⟩

/-- Exact evaluation `F(2, 2) = 9` (the distinct-element two-color Schur threshold). -/
@[simp] theorem folkmanNumber_two_two : folkmanNumber 2 2 = 9 := by
  apply le_antisymm
  · exact folkmanNumber_le_iff.mpr isFolkmanRamsey_nine_two_two
  · have hgt : 8 < folkmanNumber 2 2 := lt_folkmanNumber_iff.mpr not_isFolkmanRamsey_eight_two_two
    omega

/-- Nontrivial positive witness for `Combinatorics.HasMonoFiniteSums` on `ℕ → Fin 2`: a surjective
`2`-coloring admitting a monochromatic `2`-term finite-sum configuration bounded by `8`. -/
theorem exists_surjective_hasMonoFiniteSums_eight_two :
    ∃ c : ℕ → Fin 2, Function.Surjective c ∧ ∃ i : Fin 2, HasMonoFiniteSums 8 c i 2 := by
  let c : ℕ → Fin 2 := fun n ↦ if n ≤ 3 then 0 else 1
  refine ⟨c, ?_, 0, hasMonoFiniteSums_two_iff.mpr
    ⟨1, 2, Nat.zero_lt_one, by omega, by omega, by simp [c], by simp [c], by simp [c]⟩⟩
  rintro ⟨_ | _ | _, _⟩
  · exact ⟨1, by simp [c]⟩
  · exact ⟨4, by simp [c]⟩
  · omega

/-- Nontrivial negative witness for `Combinatorics.HasMonoFiniteSums` on `ℕ → Fin 2`: a surjective
`2`-coloring avoiding monochromatic `2`-term finite-sum configurations bounded by `8`. -/
theorem exists_surjective_not_hasMonoFiniteSums_eight_two :
    ∃ c : ℕ → Fin 2, Function.Surjective c ∧ ∀ i : Fin 2, ¬ HasMonoFiniteSums 8 c i 2 := by
  refine ⟨folkmanTwoTwoLowerColoring, ?_, not_hasMonoFiniteSums_folkmanTwoTwoLowerColoring⟩
  rintro ⟨_ | _ | _, _⟩
  · exact ⟨1, by simp [folkmanTwoTwoLowerColoring]⟩
  · exact ⟨3, by simp [folkmanTwoTwoLowerColoring]⟩
  · omega

/-- Nontrivial positive witness for `Combinatorics.IsFolkmanRamsey` on `Fin 2` at length `2`. -/
theorem exists_isFolkmanRamsey_two_two :
    ∃ N : ℕ, 2 ≤ N ∧ IsFolkmanRamsey N (fun _ : Fin 2 ↦ 2) :=
  ⟨9, by omega, isFolkmanRamsey_nine_two_two⟩

/-- Nontrivial negative witness for `Combinatorics.IsFolkmanRamsey` on `Fin 2` at length `2`. -/
theorem exists_not_isFolkmanRamsey_two_two :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ IsFolkmanRamsey N (fun _ : Fin 2 ↦ 2) :=
  ⟨8, by omega, not_isFolkmanRamsey_eight_two_two⟩

end SmallValues

/-! ### 4. Hindman's sum-product conjecture -/

section HindmanSumProd

variable {R κ κ' : Type*}

/-- A coloring `c : R → κ` is monochromatic on the nonempty finite sums and nonempty finite
products of a tuple `x : Fin n → R` with color `col` if every nonempty `s : Finset (Fin n)`
satisfies both `c (∑ i ∈ s, x i) = col` and `c (∏ i ∈ s, x i) = col`. -/
def HasMonoSumProd [AddCommMonoid R] [CommMonoid R] (c : R → κ) (col : κ)
    {n : ℕ} (x : Fin n → R) : Prop :=
  (∀ s : Finset (Fin n), s.Nonempty → c (∑ i ∈ s, x i) = col) ∧
  (∀ s : Finset (Fin n), s.Nonempty → c (∏ i ∈ s, x i) = col)

/-- Definitional equality for `Combinatorics.HasMonoSumProd`. -/
theorem hasMonoSumProd_def [AddCommMonoid R] [CommMonoid R] (c : R → κ) (col : κ)
    {n : ℕ} (x : Fin n → R) :
    HasMonoSumProd c col x =
      ((∀ s : Finset (Fin n), s.Nonempty → c (∑ i ∈ s, x i) = col) ∧
       (∀ s : Finset (Fin n), s.Nonempty → c (∏ i ∈ s, x i) = col)) := rfl

/-- Unfolding equivalence for `Combinatorics.HasMonoSumProd`. -/
@[simp, grind =] theorem hasMonoSumProd_iff [AddCommMonoid R] [CommMonoid R]
    {c : R → κ} {col : κ} {n : ℕ} {x : Fin n → R} :
    HasMonoSumProd c col x ↔
      (∀ s : Finset (Fin n), s.Nonempty → c (∑ i ∈ s, x i) = col) ∧
      (∀ s : Finset (Fin n), s.Nonempty → c (∏ i ∈ s, x i) = col) := Iff.rfl

/-- Every coordinate `x i` receives color `col` under `Combinatorics.HasMonoSumProd`. -/
theorem HasMonoSumProd.apply_eq [AddCommMonoid R] [CommMonoid R]
    {c : R → κ} {col : κ} {n : ℕ} {x : Fin n → R}
    (h : HasMonoSumProd c col x) (i : Fin n) : c (x i) = col := by
  simpa using h.1 {i} (Finset.singleton_nonempty i)

/-- Pushforward of `Combinatorics.HasMonoSumProd` along a palette map `f : κ → κ'`. -/
theorem HasMonoSumProd.map_color [AddCommMonoid R] [CommMonoid R]
    {c : R → κ} {col : κ} {n : ℕ} {x : Fin n → R} (f : κ → κ')
    (h : HasMonoSumProd c col x) : HasMonoSumProd (f ∘ c) (f col) x :=
  ⟨fun s hs ↦ congrArg f (h.1 s hs), fun s hs ↦ congrArg f (h.2 s hs)⟩

/-- Palette-equivalence invariance of `Combinatorics.HasMonoSumProd`. -/
theorem hasMonoSumProd_comp_equiv [AddCommMonoid R] [CommMonoid R] (e : κ ≃ κ')
    {c : R → κ} {col : κ} {n : ℕ} {x : Fin n → R} :
    HasMonoSumProd (e ∘ c) (e col) x ↔ HasMonoSumProd c col x :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm, fun h ↦ h.map_color e⟩

/-- Reindexing along an injective index map preserves `Combinatorics.HasMonoSumProd`. -/
theorem HasMonoSumProd.comp_injective [AddCommMonoid R] [CommMonoid R]
    {c : R → κ} {col : κ} {m n : ℕ} {x : Fin n → R} {f : Fin m → Fin n}
    (hf : Function.Injective f) (h : HasMonoSumProd c col x) :
    HasMonoSumProd c col (x ∘ f) := by
  classical
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hsum := h.1 (s.image f) (hs.image f)
    rwa [Finset.sum_image (fun _ _ _ _ heq ↦ hf heq)] at hsum
  · have hprod := h.2 (s.image f) (hs.image f)
    rwa [Finset.prod_image (fun _ _ _ _ heq ↦ hf heq)] at hprod

/-- Pair characterization of `Combinatorics.HasMonoSumProd` at length `n = 2`: `x 0`, `x 1`,
`x 0 + x 1`, and `x 0 * x 1` all receive color `col`. -/
theorem hasMonoSumProd_pair_iff [AddCommMonoid R] [CommMonoid R]
    {c : R → κ} {col : κ} {x : Fin 2 → R} :
    HasMonoSumProd c col x ↔
      c (x 0) = col ∧ c (x 1) = col ∧ c (x 0 + x 1) = col ∧ c (x 0 * x 1) = col := by
  constructor
  · intro h
    have hadd := h.1 {0, 1} (by simp)
    have hmul := h.2 {0, 1} (by simp)
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hadd
    rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hmul
    exact ⟨h.apply_eq 0, h.apply_eq 1, hadd, hmul⟩
  · rintro ⟨h0, h1, hadd, hmul⟩
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rcases finset_fin2_eq_cases hs with rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; exact hadd
    · rcases finset_fin2_eq_cases hs with rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]; exact hmul

/-- **Hindman's sum-product conjecture** (open): for every `n ≥ 2` and every finite coloring of
the positive integers, there exist positive integers `x 0, ..., x (n - 1)` all of whose nonempty
subset sums and nonempty subset products receive the same color. -/
def HindmanSumProdConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (κ : Type) [Finite κ] (c : ℕ → κ),
    ∃ (col : κ) (x : Fin n → ℕ), (∀ i, 0 < x i) ∧ HasMonoSumProd c col x

/-- Definitional equality for `Combinatorics.HindmanSumProdConjecture`. -/
theorem hindmanSumProdConjecture_def :
    HindmanSumProdConjecture =
      ∀ (n : ℕ), 2 ≤ n → ∀ (κ : Type) [Finite κ] (c : ℕ → κ),
        ∃ (col : κ) (x : Fin n → ℕ), (∀ i, 0 < x i) ∧ HasMonoSumProd c col x := rfl

/-- Equivalence of `Combinatorics.HindmanSumProdConjecture` with finite colorings into `Fin r`. -/
theorem hindmanSumProdConjecture_iff_fin :
    HindmanSumProdConjecture ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (r : ℕ) (c : ℕ → Fin r),
        ∃ (col : Fin r) (x : Fin n → ℕ), (∀ i, 0 < x i) ∧ HasMonoSumProd c col x := by
  refine ⟨fun h n hn r c ↦ h n hn (Fin r) c, fun h n hn κ _ c ↦ ?_⟩
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨col, x, hpos, hmono⟩ := h n hn r (e ∘ c)
  have hc : e.symm ∘ (e ∘ c) = c := by ext m; simp
  exact ⟨e.symm col, x, hpos, by simpa [hc] using hmono.map_color e.symm⟩

private lemma pnat_coe_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) :=
  map_prod PNat.coeMonoidHom f s

/-- Equivalence of `Combinatorics.HindmanSumProdConjecture` with finite colorings of `ℕ+`. -/
theorem hindmanSumProdConjecture_iff_pnat :
    HindmanSumProdConjecture ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (r : ℕ) (c : ℕ+ → Fin r),
        ∃ (col : Fin r) (x : Fin n → ℕ+),
          (∀ (s : Finset (Fin n)) (hs : s.Nonempty),
            c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ ↦ (x i).property) hs⟩ = col) ∧
          (∀ s : Finset (Fin n), s.Nonempty → c (∏ i ∈ s, x i) = col) := by
  rw [hindmanSumProdConjecture_iff_fin]
  constructor
  · intro h n hn r c
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Fin.elim0 (c 1)
    · let c' : ℕ → Fin r := fun m ↦ if hm : 0 < m then c ⟨m, hm⟩ else ⟨0, hr⟩
      obtain ⟨col, x, hpos, hmono⟩ := h n hn r c'
      let x' : Fin n → ℕ+ := fun i ↦ ⟨x i, hpos i⟩
      refine ⟨col, x', fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hsum_pos : 0 < ∑ i ∈ s, x i := Finset.sum_pos (fun i _ ↦ hpos i) hs
        simpa [c', x', hsum_pos] using hmono.1 s hs
      · have hval : ((∏ i ∈ s, x' i : ℕ+) : ℕ) = ∏ i ∈ s, x i := pnat_coe_prod s x'
        have hprod_pos : 0 < ∏ i ∈ s, x i := hval ▸ (∏ i ∈ s, x' i).property
        have hmk : (⟨∏ i ∈ s, x i, hprod_pos⟩ : ℕ+) = ∏ i ∈ s, x' i := Subtype.ext hval.symm
        simpa [c', hprod_pos, hmk] using hmono.2 s hs
  · intro h n hn r c
    obtain ⟨col, x, hsum, hprod⟩ := h n hn r (fun m ↦ c m.val)
    refine ⟨col, fun i ↦ (x i).val, fun i ↦ (x i).property, fun s hs ↦ hsum s hs, fun s hs ↦ ?_⟩
    have hval : (∏ i ∈ s, (x i).val) = (∏ i ∈ s, x i : ℕ+).val := (pnat_coe_prod s x).symm
    rw [hval]
    exact hprod s hs

/-- **Pair case (`n = 2`) of Hindman's sum-product conjecture** (open): every finite coloring of
the positive integers admits a monochromatic quadruple `{x, y, x + y, x * y}` with `0 < x` and
`0 < y`. -/
def HindmanPairSumProdConjecture : Prop :=
  ∀ (κ : Type) [Finite κ] (c : ℕ → κ),
    ∃ (col : κ) (x y : ℕ), 0 < x ∧ 0 < y ∧
      c x = col ∧ c y = col ∧ c (x + y) = col ∧ c (x * y) = col

/-- Definitional equality for `Combinatorics.HindmanPairSumProdConjecture`. -/
theorem hindmanPairSumProdConjecture_def :
    HindmanPairSumProdConjecture =
      ∀ (κ : Type) [Finite κ] (c : ℕ → κ),
        ∃ (col : κ) (x y : ℕ), 0 < x ∧ 0 < y ∧
          c x = col ∧ c y = col ∧ c (x + y) = col ∧ c (x * y) = col := rfl

/-- Equivalence of `Combinatorics.HindmanPairSumProdConjecture` with finite colorings into
`Fin r`. -/
theorem hindmanPairSumProdConjecture_iff_fin :
    HindmanPairSumProdConjecture ↔
      ∀ (r : ℕ) (c : ℕ → Fin r),
        ∃ (col : Fin r) (x y : ℕ), 0 < x ∧ 0 < y ∧
          c x = col ∧ c y = col ∧ c (x + y) = col ∧ c (x * y) = col := by
  refine ⟨fun h r c ↦ h (Fin r) c, fun h κ _ c ↦ ?_⟩
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨col, x, y, hx, hy, hcx, hcy, hadd, hmul⟩ := h r (e ∘ c)
  exact ⟨e.symm col, x, y, hx, hy,
    by simpa [Function.comp_apply] using congrArg e.symm hcx,
    by simpa [Function.comp_apply] using congrArg e.symm hcy,
    by simpa [Function.comp_apply] using congrArg e.symm hadd,
    by simpa [Function.comp_apply] using congrArg e.symm hmul⟩

/-- Conditional (under standard Lean axioms) implication: `Combinatorics.HindmanSumProdConjecture`
implies its pair
specialization `Combinatorics.HindmanPairSumProdConjecture`. -/
theorem hindmanPairSumProdConjecture_of_hindmanSumProdConjecture
    (h : HindmanSumProdConjecture) : HindmanPairSumProdConjecture := by
  intro κ _ c
  obtain ⟨col, x, hpos, hmono⟩ := h 2 le_rfl κ c
  obtain ⟨h0, h1, hadd, hmul⟩ := hasMonoSumProd_pair_iff.mp hmono
  exact ⟨col, x 0, x 1, hpos 0, hpos 1, h0, h1, hadd, hmul⟩

/-- Sharpness witness for positivity: if `0` is allowed, the constant zero tuple trivially
satisfies `Combinatorics.HasMonoSumProd` for every coloring `c : R → κ` of a commutative
semiring. -/
theorem hasMonoSumProd_zero_const [CommSemiring R] (c : R → κ) (n : ℕ) :
    HasMonoSumProd c (c 0) (fun _ : Fin n ↦ (0 : R)) :=
  ⟨fun _ _ ↦ by simp, fun _ ⟨_, hi⟩ ↦ by rw [Finset.prod_eq_zero hi rfl]⟩

/-- The `2`-adic valuation parity coloring `n ↦ v₂(n) mod 2` of `ℕ` into `Fin 2`. -/
def twoAdicParityColoring (n : ℕ) : Fin 2 :=
  ⟨n.factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Definitional formula for `Combinatorics.twoAdicParityColoring`. -/
theorem twoAdicParityColoring_def (n : ℕ) :
    twoAdicParityColoring n = ⟨n.factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := rfl

/-- `Combinatorics.twoAdicParityColoring` is surjective onto `Fin 2`. -/
theorem twoAdicParityColoring_surjective : Function.Surjective twoAdicParityColoring := by
  rintro ⟨_ | _ | _, _⟩
  · exact ⟨1, by ext; simp [twoAdicParityColoring]⟩
  · exact ⟨2, by ext; simp [twoAdicParityColoring, Nat.Prime.factorization_self Nat.prime_two]⟩
  · omega

/-- Non-triviality witness for `Combinatorics.HindmanPairSumProdConjecture`: the diagonal pair
`(2, 2)` fails `Combinatorics.HasMonoSumProd` under `Combinatorics.twoAdicParityColoring` because
`v₂(2) = 1` while `v₂(2 + 2) = v₂(4) = 2`. -/
theorem not_hasMonoSumProd_twoAdicParityColoring_two_two (col : Fin 2) :
    ¬ HasMonoSumProd twoAdicParityColoring col (fun _ : Fin 2 ↦ (2 : ℕ)) := by
  rw [hasMonoSumProd_pair_iff]
  rintro ⟨h2, _, h4, _⟩
  have hval := congrArg Fin.val (h2.trans h4.symm)
  have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have hf4 : (4 : ℕ).factorization 2 = 2 := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := rfl
    rw [h4eq, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  simp [twoAdicParityColoring, hf2, hf4] at hval

/-- Nontrivial positive witness for `Combinatorics.HasMonoSumProd` on `ℕ → Fin 2`: a surjective
`2`-coloring admitting the positive tuple `(2, 2)` with monochromatic nonempty sums and
products. -/
theorem exists_surjective_hasMonoSumProd_two :
    ∃ c : ℕ → Fin 2, Function.Surjective c ∧
      ∃ (col : Fin 2) (x : Fin 2 → ℕ), (∀ i, 0 < x i) ∧ HasMonoSumProd c col x := by
  let c : ℕ → Fin 2 := fun n ↦ if n = 1 then 0 else 1
  refine ⟨c, ?_, 1, fun _ ↦ 2, fun _ ↦ Nat.zero_lt_two, hasMonoSumProd_pair_iff.mpr (by simp [c])⟩
  rintro ⟨_ | _ | _, _⟩
  · exact ⟨1, by simp [c]⟩
  · exact ⟨2, by simp [c]⟩
  · omega

end HindmanSumProd

end Combinatorics
