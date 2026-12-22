module

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

import PaperLib.GroupTheory.FiniteAbelian.Olson
import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Zero-Sum Subsequence Counting and Logarithmic Exponent Bounds for Davenport's Constant

This module develops two foundational quantitative results on zero-sum subsequences and Davenport's
constant $D(G)$ of a finite abelian group $G$:

1. **Zero-sum subsequence counting (van Emde Boas--Kruyswijk 1969 / Alford--Granville--Pomerance
   1994, Proposition 1.2)**:
   For any finite additive abelian group $G$ with $s = D(G)$, any natural numbers $s \le t \le v$,
   and any sequence $g : \mathrm{Fin}\,v \to G$, the collection
   `AddCommGroup.zeroSumSubseqFinsets g t s` of subsets $I \subseteq \mathrm{Fin}\,v$ satisfying
   $t - s < |I| \le t$ (with truncated $\mathbb{N}$ subtraction) and $\sum_{i \in I} g_i = 0$
   satisfies
   \[
     \binom{v}{t} \le |\mathcal{Z}_{t, s}(g)| \cdot \binom{v}{s},
   \]
   and similarly for multiplicative commutative groups (`CommGroup.oneProdSubseqFinsets`).
2. **Exponent-logarithm upper bound (van Emde Boas--Kruyswijk 1969, Theorem 2 / Meshulam 1990,
   Theorem 1)**:
   For every finite abelian group $G$ of order $|G|$ and exponent $\exp(G)$,
   \[
     D(G) \le \exp(G)\,\Bigl(1 + \log\frac{|G|}{\exp(G)}\Bigr),
   \]
   with strict inequality whenever $G$ is not cyclic. Specializing to
   $(\mathbb{Z}/L\mathbb{Z})^\times$ for any natural number $L \ge 1$ expresses the bound in terms
   of Euler's totient $\varphi(L)$ and Carmichael's function $\lambda(L)$, accompanied by verified
   cyclic equality ($L = 3$) and non-cyclic strict inequality ($L = 8$) witnesses.

## References

* P. van Emde Boas and D. Kruyswijk (1969), *A combinatorial problem on finite Abelian groups III*,
  Math. Centrum Amsterdam ZW 1969-008.
* R. Meshulam (1990), *An uncertainty inequality and zero subsums*, Discrete Math. 84(2), 197--200.
* W. R. Alford, A. Granville, and C. Pomerance (1994), *There are infinitely many Carmichael
  numbers*, Ann. of Math. (2) 139(3), 703--722.
* Thomas Wright, *Carmichael numbers and least common multiples of $p-1$*, arXiv:2409.16397
  (2024) (source licensed under CC BY 4.0).

## Main declarations

* **Zero-sum and one-product subsequence finsets and fiberwise counting**:
  `AddCommGroup.zeroSumSubseqFinsets`, `AddCommGroup.zeroSumSubseqFinsets_def`,
  `AddCommGroup.mem_zeroSumSubseqFinsets_iff`,
  `AddCommGroup.choose_le_card_zeroSumSubseqFinsets_mul_choose`,
  `AddCommGroup.choose_div_choose_le_card_zeroSumSubseqFinsets`,
  `CommGroup.oneProdSubseqFinsets`, `CommGroup.oneProdSubseqFinsets_def`,
  `CommGroup.mem_oneProdSubseqFinsets_iff`,
  `CommGroup.oneProdSubseqFinsets_eq_zeroSumSubseqFinsets`,
  `CommGroup.choose_le_card_oneProdSubseqFinsets_mul_choose`,
  `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets`.
* **Exponent-logarithm bounds and $(\mathbb{Z}/L\mathbb{Z})^\times$ specializations**:
  `AddCommGroup.davenportConstant_le_exponent_mul_one_add_log`,
  `AddCommGroup.davenportConstant_lt_exponent_mul_one_add_log_of_not_isAddCyclic`,
  `CommGroup.davenportConstant_le_exponent_mul_one_add_log`,
  `CommGroup.davenportConstant_lt_exponent_mul_one_add_log_of_not_isCyclic`,
  `ZMod.units_davenportConstant_le`,
  `ZMod.units_davenportConstant_lt_of_carmichael_lt_totient`.
* **Concrete witnesses**:
  `ZMod.units_davenportConstant_three_eq`, `ZMod.units_davenportConstant_eight_lt`.
-/

public section

/-! ### 1. Zero-sum and one-product subsequence counting -/

namespace AddCommGroup

section ZeroSumSubseqFinsets

variable {G : Type*} [AddCommGroup G]

/-- The finset of index subsets $I \subseteq \mathrm{Fin}\,v$ satisfying $t - r < |I| \le t$
(using truncated $\mathbb{N}$ subtraction, so $I$ is nonempty even when $r > t$) and
$\sum_{i \in I} g_i = 0$ for a finite sequence $g : \mathrm{Fin}\,v \to G$. -/
@[expose]
noncomputable def zeroSumSubseqFinsets {v : ℕ} (g : Fin v → G) (t r : ℕ) :
    Finset (Finset (Fin v)) := by
  classical
  exact Finset.univ.filter fun I ↦ t - r < I.card ∧ I.card ≤ t ∧ ∑ i ∈ I, g i = 0

/-- Definitional unfolding of `AddCommGroup.zeroSumSubseqFinsets`. -/
theorem zeroSumSubseqFinsets_def {v : ℕ} (g : Fin v → G) (t r : ℕ) :
    zeroSumSubseqFinsets g t r = by
      classical
      exact Finset.univ.filter fun I ↦ t - r < I.card ∧ I.card ≤ t ∧ ∑ i ∈ I, g i = 0 := by
  rfl

/-- Membership characterization for `AddCommGroup.zeroSumSubseqFinsets`. -/
@[simp, grind =]
theorem mem_zeroSumSubseqFinsets_iff {v : ℕ} {g : Fin v → G} {t r : ℕ} {I : Finset (Fin v)} :
    I ∈ zeroSumSubseqFinsets g t r ↔ t - r < I.card ∧ I.card ≤ t ∧ ∑ i ∈ I, g i = 0 := by
  classical
  simp [zeroSumSubseqFinsets]

private lemma exists_zeroSum_subset_card_sdiff_lt [Finite G] {v : ℕ} (g : Fin v → G) :
    ∀ k : ℕ, ∀ T : Finset (Fin v), T.card = k →
      ∃ I : Finset (Fin v), I ⊆ T ∧ ∑ i ∈ I, g i = 0 ∧ (T \ I).card < davenportConstant G := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hT
    by_cases hlt : T.card < davenportConstant G
    · exact ⟨∅, Finset.empty_subset T, Finset.sum_empty, by simpa using hlt⟩
    · have hle : davenportConstant G ≤ T.card := Nat.not_lt.mp hlt
      let e : Fin T.card ≃ T := (Finset.equivFin T).symm
      have hnot := not_isZeroSumFree_of_davenportConstant_le hle (fun j ↦ g (e j).val)
      obtain ⟨S, hSne, hSsum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp hnot
      let emb : Fin T.card ↪ Fin v := ⟨fun j ↦ (e j).val, Subtype.val_injective.comp e.injective⟩
      let I₁ : Finset (Fin v) := S.map emb
      have hI₁_sub : I₁ ⊆ T := by
        intro i hi
        rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
        exact (e j).property
      have hI₁_ne : I₁.Nonempty := Finset.map_nonempty.mpr hSne
      have hI₁_sum : ∑ i ∈ I₁, g i = 0 := by
        simpa [I₁, emb, Finset.sum_map] using hSsum
      have hrem_lt : (T \ I₁).card < k := by
        rw [← hT, Finset.card_sdiff_of_subset hI₁_sub]
        exact Nat.sub_lt (Nat.lt_of_lt_of_le (davenportConstant_pos G) hle) hI₁_ne.card_pos
      obtain ⟨I₂, hI₂_sub, hI₂_sum, hI₂_rem⟩ := ih (T \ I₁).card hrem_lt (T \ I₁) rfl
      have hI₂_sub_T : I₂ ⊆ T := hI₂_sub.trans Finset.sdiff_subset
      have hdisj : Disjoint I₁ I₂ :=
        Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ (Finset.mem_sdiff.mp (hI₂_sub hi₂)).2 hi₁
      have hsdiff_union : (T \ I₁) \ I₂ = T \ (I₁ ∪ I₂) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      refine ⟨I₁ ∪ I₂, Finset.union_subset hI₁_sub hI₂_sub_T, ?_, ?_⟩
      · rw [Finset.sum_union hdisj, hI₁_sum, hI₂_sum, add_zero]
      · rwa [← hsdiff_union]

private lemma nat_choose_le_of_le_of_twice_le {v b s : ℕ} (hbs : b ≤ s) (hsv : 2 * s ≤ v) :
    v.choose b ≤ v.choose s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbs
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : b ≤ b + d := Nat.le_add_right b d
    have h2 : 2 * (b + d) ≤ v := by omega
    refine (ih h1 h2).trans ?_
    have hstep : v.choose (b + d) * (v - (b + d)) = v.choose (b + d + 1) * (b + d + 1) := by
      simpa [Nat.add_assoc] using (Nat.choose_succ_right_eq v (b + d)).symm
    have hle_rhs : b + d + 1 ≤ v - (b + d) := by omega
    exact Nat.le_of_mul_le_mul_right
      (hstep ▸ Nat.mul_le_mul_left (v.choose (b + d)) hle_rhs) (by omega)

/-- **van Emde Boas--Kruyswijk / Alford--Granville--Pomerance subsequence counting bound**:
for a finite additive abelian group $G$ with $s = D(G)$, natural numbers $s \le t \le v$, and any
sequence $g : \mathrm{Fin}\,v \to G$,
\[
  \binom{v}{t} \le |\mathcal{Z}_{t, s}(g)| \cdot \binom{v}{s}.
\] -/
theorem choose_le_card_zeroSumSubseqFinsets_mul_choose [Finite G] {v t : ℕ} (g : Fin v → G)
    (hst : davenportConstant G ≤ t) (htv : t ≤ v) :
    v.choose t ≤
      (zeroSumSubseqFinsets g t (davenportConstant G)).card * v.choose (davenportConstant G) := by
  classical
  set s := davenportConstant G
  set 𝒵 := zeroSumSubseqFinsets g t s
  by_cases hsv : 2 * s ≤ v
  · set 𝒯 := (Finset.univ : Finset (Fin v)).powersetCard t
    have hex : ∀ T : Finset (Fin v), ∃ I : Finset (Fin v), T ∈ 𝒯 → I ∈ 𝒵 ∧ I ⊆ T := by
      intro T
      by_cases hT : T ∈ 𝒯
      · have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
        obtain ⟨I, hIT, hIsum, hrem⟩ := exists_zeroSum_subset_card_sdiff_lt g t T hTcard
        have hIcard : I.card ≤ t := (Finset.card_le_card hIT).trans_eq hTcard
        rw [Finset.card_sdiff_of_subset hIT, hTcard] at hrem
        exact ⟨I, fun _ ↦ ⟨mem_zeroSumSubseqFinsets_iff.mpr ⟨by omega, hIcard, hIsum⟩, hIT⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hT⟩
    choose f hf using hex
    have h𝒯_card : 𝒯.card = v.choose t := by
      simp [𝒯, Finset.card_powersetCard]
    have hfib_sum : 𝒯.card = ∑ I ∈ 𝒵, (𝒯.filter fun T ↦ f T = I).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (s := 𝒯) (t := 𝒵) fun T hT ↦ (hf T hT).1
    rw [← h𝒯_card, hfib_sum]
    refine (Finset.sum_le_sum fun I hI ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul])
    obtain ⟨hI_gt, hI_le, _⟩ := mem_zeroSumSubseqFinsets_iff.mp hI
    let ℱ := (Finset.univ \ I).powersetCard (t - I.card)
    have hinj : Set.InjOn (fun T : Finset (Fin v) ↦ T \ I) (𝒯.filter fun T ↦ f T = I) := by
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      obtain ⟨hT₁𝒯, h₁_eq⟩ := Finset.mem_filter.mp hT₁
      obtain ⟨hT₂𝒯, h₂_eq⟩ := Finset.mem_filter.mp hT₂
      have hsub₁ : I ⊆ T₁ := h₁_eq ▸ (hf T₁ hT₁𝒯).2
      have hsub₂ : I ⊆ T₂ := h₂_eq ▸ (hf T₂ hT₂𝒯).2
      rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, heq]
    have hmaps : Set.MapsTo (fun T : Finset (Fin v) ↦ T \ I) (𝒯.filter fun T ↦ f T = I) ℱ := by
      intro T hT
      obtain ⟨hT𝒯, h₁_eq⟩ := Finset.mem_filter.mp hT
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT𝒯).2
      have hsub : I ⊆ T := h₁_eq ▸ (hf T hT𝒯).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨_, hxnot⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩
      · rw [Finset.card_sdiff_of_subset hsub, hTcard]
    have hcard_le : (𝒯.filter fun T ↦ f T = I).card ≤ ℱ.card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    have hℱ_card : ℱ.card = (v - I.card).choose (t - I.card) := by
      have huniv_diff : (Finset.univ \ I : Finset (Fin v)).card = v - I.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      simp [ℱ, Finset.card_powersetCard, huniv_diff]
    refine hcard_le.trans (hℱ_card ▸ ?_)
    refine (Nat.choose_le_choose (t - I.card) (Nat.sub_le v I.card)).trans ?_
    exact nat_choose_le_of_le_of_twice_le (by omega) hsv
  · have huniv_card : t ≤ (Finset.univ : Finset (Fin v)).card := by simpa using htv
    obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq huniv_card
    obtain ⟨I, hIT, hIsum, hrem⟩ := exists_zeroSum_subset_card_sdiff_lt g t T hTcard
    have hIcard : I.card ≤ t := (Finset.card_le_card hIT).trans_eq hTcard
    rw [Finset.card_sdiff_of_subset hIT, hTcard] at hrem
    have hI_mem : I ∈ 𝒵 := mem_zeroSumSubseqFinsets_iff.mpr ⟨by omega, hIcard, hIsum⟩
    have h𝒵_pos : 1 ≤ 𝒵.card := Finset.card_pos.mpr ⟨I, hI_mem⟩
    have hchoose_le : v.choose t ≤ v.choose s := by
      rw [← Nat.choose_symm htv, ← Nat.choose_symm (hst.trans htv)]
      exact nat_choose_le_of_le_of_twice_le (by omega) (by omega)
    calc v.choose t ≤ 1 * v.choose s := by simpa using hchoose_le
      _ ≤ 𝒵.card * v.choose s := Nat.mul_le_mul_right _ h𝒵_pos

/-- Real-division form of `AddCommGroup.choose_le_card_zeroSumSubseqFinsets_mul_choose`:
$\binom{v}{t} / \binom{v}{s} \le |\mathcal{Z}_{t, s}(g)|$ for $s = D(G)$ and $s \le t \le v$. -/
theorem choose_div_choose_le_card_zeroSumSubseqFinsets [Finite G] {v t : ℕ} (g : Fin v → G)
    (hst : davenportConstant G ≤ t) (htv : t ≤ v) :
    (v.choose t : ℝ) / (v.choose (davenportConstant G) : ℝ) ≤
      (zeroSumSubseqFinsets g t (davenportConstant G)).card := by
  have hpos : (0 : ℝ) < (v.choose (davenportConstant G) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hst.trans htv))
  rw [div_le_iff₀ hpos]
  exact_mod_cast choose_le_card_zeroSumSubseqFinsets_mul_choose g hst htv

end ZeroSumSubseqFinsets

end AddCommGroup

namespace CommGroup

section OneProdSubseqFinsets

variable {G : Type*} [CommGroup G]

/-- The finset of index subsets $I \subseteq \mathrm{Fin}\,v$ satisfying $t - r < |I| \le t$
(using truncated $\mathbb{N}$ subtraction, so $I$ is nonempty even when $r > t$) and
$\prod_{i \in I} g_i = 1$ for a finite sequence $g : \mathrm{Fin}\,v \to G$. -/
@[expose]
noncomputable def oneProdSubseqFinsets {v : ℕ} (g : Fin v → G) (t r : ℕ) :
    Finset (Finset (Fin v)) := by
  classical
  exact Finset.univ.filter fun I ↦ t - r < I.card ∧ I.card ≤ t ∧ ∏ i ∈ I, g i = 1

/-- Definitional unfolding of `CommGroup.oneProdSubseqFinsets`. -/
theorem oneProdSubseqFinsets_def {v : ℕ} (g : Fin v → G) (t r : ℕ) :
    oneProdSubseqFinsets g t r = by
      classical
      exact Finset.univ.filter fun I ↦ t - r < I.card ∧ I.card ≤ t ∧ ∏ i ∈ I, g i = 1 := by
  rfl

/-- Membership characterization for `CommGroup.oneProdSubseqFinsets`. -/
@[simp, grind =]
theorem mem_oneProdSubseqFinsets_iff {v : ℕ} {g : Fin v → G} {t r : ℕ} {I : Finset (Fin v)} :
    I ∈ oneProdSubseqFinsets g t r ↔ t - r < I.card ∧ I.card ≤ t ∧ ∏ i ∈ I, g i = 1 := by
  classical
  simp [oneProdSubseqFinsets]

/-- Identification of `CommGroup.oneProdSubseqFinsets` with
`AddCommGroup.zeroSumSubseqFinsets` on `Additive G`. -/
theorem oneProdSubseqFinsets_eq_zeroSumSubseqFinsets {v : ℕ} (g : Fin v → G) (t r : ℕ) :
    oneProdSubseqFinsets g t r =
      AddCommGroup.zeroSumSubseqFinsets (fun i ↦ Additive.ofMul (g i)) t r := by
  ext I
  simp only [mem_oneProdSubseqFinsets_iff, AddCommGroup.mem_zeroSumSubseqFinsets_iff,
    ← ofMul_prod, ofMul_eq_zero]

/-- Multiplicative van Emde Boas--Kruyswijk / Alford--Granville--Pomerance subsequence counting
bound: for a finite commutative group $G$ with $s = D(G)$, natural numbers $s \le t \le v$, and
any sequence $g : \mathrm{Fin}\,v \to G$,
$\binom{v}{t} \le |\mathcal{P}_{t, s}(g)| \cdot \binom{v}{s}$. -/
theorem choose_le_card_oneProdSubseqFinsets_mul_choose [Finite G] {v t : ℕ} (g : Fin v → G)
    (hst : davenportConstant G ≤ t) (htv : t ≤ v) :
    v.choose t ≤
      (oneProdSubseqFinsets g t (davenportConstant G)).card * v.choose (davenportConstant G) := by
  rw [oneProdSubseqFinsets_eq_zeroSumSubseqFinsets, davenportConstant_def] at *
  exact AddCommGroup.choose_le_card_zeroSumSubseqFinsets_mul_choose _ hst htv

/-- Real-division form of `CommGroup.choose_le_card_oneProdSubseqFinsets_mul_choose`:
$\binom{v}{t} / \binom{v}{s} \le |\mathcal{P}_{t, s}(g)|$ for $s = D(G)$ and $s \le t \le v$. -/
theorem choose_div_choose_le_card_oneProdSubseqFinsets [Finite G] {v t : ℕ} (g : Fin v → G)
    (hst : davenportConstant G ≤ t) (htv : t ≤ v) :
    (v.choose t : ℝ) / (v.choose (davenportConstant G) : ℝ) ≤
      (oneProdSubseqFinsets g t (davenportConstant G)).card := by
  rw [oneProdSubseqFinsets_eq_zeroSumSubseqFinsets, davenportConstant_def] at *
  exact AddCommGroup.choose_div_choose_le_card_zeroSumSubseqFinsets _ hst htv

end OneProdSubseqFinsets

end CommGroup

/-! ### 2. Exponent-logarithm upper bounds on Davenport's constant -/

namespace AddCommGroup

section ExponentLogBound

private lemma addOrderOf_dvd_exponent' {G : Type*} [AddMonoid G] (x : G) :
    addOrderOf x ∣ AddMonoid.exponent G := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  have h1 : (Multiplicative.ofAdd x) ^ Monoid.exponent (Multiplicative G) = 1 :=
    Monoid.pow_exponent_eq_one (Multiplicative.ofAdd x)
  rw [← ofAdd_nsmul, ofAdd_eq_one] at h1
  exact h1

private noncomputable def harmonicPotential (m s : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 s, (m : ℝ) / (((u + m - 1) / m : ℕ) : ℝ)

private lemma harmonicPotential_step {m s s' : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hle : s ≤ m * (s - s')) :
    harmonicPotential m s' + (m : ℝ) ≤ harmonicPotential m s := by
  have hs'_le_s : s' ≤ s := by
    by_contra hlt
    have h0 : s - s' = 0 := by omega
    rw [h0, mul_zero] at hle
    omega
  have hdiff_pos : 0 < s - s' := by
    by_contra h0
    have heq0 : s - s' = 0 := by omega
    rw [heq0, mul_zero] at hle
    omega
  have hsplit : Finset.Icc 1 s = Finset.Icc 1 s' ∪ Finset.Icc (s' + 1) s := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 s') (Finset.Icc (s' + 1) s) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_Icc] at hu1 hu2
    omega
  conv_rhs => rw [harmonicPotential, hsplit, Finset.sum_union hdisj, ← harmonicPotential]
  refine add_le_add_right ?_ _
  have hq_pos : (0 : ℝ) < ((s - s' : ℕ) : ℝ) := Nat.cast_pos.mpr hdiff_pos
  have hterm :
      ∑ _u ∈ Finset.Icc (s' + 1) s, (m : ℝ) / ((s - s' : ℕ) : ℝ) ≤
        ∑ u ∈ Finset.Icc (s' + 1) s, (m : ℝ) / (((u + m - 1) / m : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu
    have hdiv_le : (u + m - 1) / m ≤ s - s' := by
      rw [Nat.div_le_iff_le_mul_add_pred hm]
      omega
    have hdiv_pos : (0 : ℝ) < (((u + m - 1) / m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (by omega) hm)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hdiv_pos (by exact_mod_cast hdiv_le)
  have hconst :
      ∑ _u ∈ Finset.Icc (s' + 1) s, (m : ℝ) / ((s - s' : ℕ) : ℝ) = (m : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : s + 1 - (s' + 1) = s - s' := by omega
    rw [hcard, nsmul_eq_mul, mul_div_cancel₀ _ hq_pos.ne']
  linarith

private lemma harmonicPotential_one {m : ℕ} (hm : 1 ≤ m) :
    harmonicPotential m 1 = (m : ℝ) := by
  have h1 : (1 + m - 1) / m = 1 := by
    have : 1 + m - 1 = m := by omega
    rw [this, Nat.div_self hm]
  simp [harmonicPotential]

private lemma harmonicPotential_mul_sub_one {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    harmonicPotential m (m * q - 1) =
      (m : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) - (m : ℝ) / (q : ℝ) := by
  have hsplit : Finset.Icc 1 (m * q) = insert (m * q) (Finset.Icc 1 (m * q - 1)) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have hmq1 : 1 ≤ m * q := Nat.mul_pos hm hq
    omega
  have hnotmem : m * q ∉ Finset.Icc 1 (m * q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hlast_div : (m * q + m - 1) / m = q := by
    have h1 : m * q + m - 1 = m * q + (m - 1) := by omega
    rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
  have hsum_mq :
      harmonicPotential m (m * q) =
        (m : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) := by
    have hbi :
        Finset.Icc 1 (m * q) =
          (Finset.Icc 1 q).biUnion fun j ↦ Finset.Icc ((j - 1) * m + 1) (j * m) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_biUnion]
      constructor
      · intro ⟨hu1, humq⟩
        set k := (u + m - 1) / m
        have hk1 : 1 ≤ k := Nat.div_pos (by omega) hm
        have hle : k * m ≤ u + m - 1 := Nat.div_mul_le_self _ m
        have hlt : u + m - 1 < k * m + m := Nat.lt_div_mul_add hm
        have hsub : (k - 1) * m + m = k * m := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        refine ⟨k, ⟨hk1, ?_⟩, by omega, by omega⟩
        dsimp [k]
        rw [Nat.div_le_iff_le_mul_add_pred hm]
        have hcomm : q * m + (m - 1) = m * q + (m - 1) := by ring
        omega
      · rintro ⟨j, ⟨hj1, hjq⟩, hu1, hum⟩
        have h1 : 1 ≤ (j - 1) * m + 1 := by omega
        have h2 : j * m ≤ m * q := by nlinarith
        omega
    have hdisj :
        (Finset.Icc 1 q : Set ℕ).PairwiseDisjoint
          fun j ↦ Finset.Icc ((j - 1) * m + 1) (j * m) := by
      intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_Icc] at hu1 hu2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : j₁ * m ≤ (j₂ - 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      · have : j₂ * m ≤ (j₁ - 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
    rw [harmonicPotential, hbi, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have hblock :
        ∑ u ∈ Finset.Icc ((j - 1) * m + 1) (j * m),
            (m : ℝ) / (((u + m - 1) / m : ℕ) : ℝ) =
          ∑ _u ∈ Finset.Icc ((j - 1) * m + 1) (j * m), (m : ℝ) / (j : ℝ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hu1, hum⟩ := Finset.mem_Icc.mp hu
      have hdiv_eq : (u + m - 1) / m = j := by
        apply Nat.eq_of_mul_eq_mul_left hm
        set k := (u + m - 1) / m
        have hle1 : m * k ≤ u + m - 1 := Nat.mul_div_le _ m
        have hlt1 : u + m - 1 < m * k + m := by
          have := Nat.lt_mul_div_succ (u + m - 1) hm
          rw [mul_add, mul_one] at this
          exact this
        have hjm1 : m * (j - 1) + m = m * j := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        have hum' : u ≤ m * j := by linarith
        have hu1' : m * (j - 1) + 1 ≤ u := by linarith
        have h1 : m * k < m * j + m := by omega
        have h2 : m * j < m * k + m := by omega
        have hkj : k = j := by
          have hnot1 : ¬ k < j := fun hlt ↦ by
            have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
            rw [Nat.mul_succ] at this
            omega
          have hnot2 : ¬ j < k := fun hlt ↦ by
            have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
            rw [Nat.mul_succ] at this
            omega
          omega
        rw [hkj]
      rw [hdiv_eq]
    rw [hblock, Finset.sum_const, Nat.card_Icc]
    have hcard : j * m + 1 - ((j - 1) * m + 1) = m := by
      have hjm1 : (j - 1) * m + m = j * m := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega
    rw [hcard, nsmul_eq_mul]
    ring
  have hrec :
      harmonicPotential m (m * q) =
        (m : ℝ) / (q : ℝ) + harmonicPotential m (m * q - 1) := by
    rw [harmonicPotential, hsplit, Finset.sum_insert hnotmem, hlast_div]
    rfl
  linarith

private lemma zeroSumFree_length_le_harmonic_sub {G : Type*} [AddCommGroup G] [Finite G]
    {k : ℕ} {g : Fin k → G} (hg : AddCommMonoid.IsZeroSumFree g) :
    (k : ℝ) ≤
      (AddMonoid.exponent G : ℝ) *
        (∑ j ∈ Finset.Icc 1 (Nat.card G / AddMonoid.exponent G), (1 : ℝ) / (j : ℝ)) -
      (1 : ℝ) / ((Nat.card G / AddMonoid.exponent G : ℕ) : ℝ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set m := AddMonoid.exponent G
  set n := Nat.card G
  set q := n / m
  have hm_dvd : m ∣ n := AddGroup.exponent_dvd_nat_card
  have hn_pos : 0 < n := Nat.card_pos
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd hn_pos
  have hm_ne0 : m ≠ 0 := by omega
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hn_pos hm_dvd) hm_pos
  have hmq_eq : m * q = n := Nat.mul_div_cancel' hm_dvd
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero]
    have h1_mem : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, hq_pos⟩
    have hsum_ge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      have hle := Finset.single_le_sum (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))
        (fun _ _ ↦ by positivity) h1_mem
      simpa using hle
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hinv_le1 : (1 : ℝ) / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq_ge1 (by positivity)
    nlinarith
  · let P : Polynomial ℂ := Polynomial.X ^ m - 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff m) h0
      simp [P, Polynomial.coeff_one, hm_ne0] at hc
    have hP_deg : P.natDegree = m := by
      simpa [P] using Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := m) (1 : ℂ)
    let U : Finset ℂ := P.roots.toFinset
    have hU_card : U.card ≤ m :=
      (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans_eq hP_deg)
    have hchar_mem_U : ∀ (χ : AddChar G ℂ) (x : G), χ x ∈ U := by
      intro χ x
      have hx_ord : m • x = 0 := by
        obtain ⟨c, hc⟩ := addOrderOf_dvd_exponent' x
        have hm_eq : m = addOrderOf x * c := hc
        rw [hm_eq, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
      have hpow : χ x ^ m = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, hx_ord, AddChar.map_zero_eq_one]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hpow]
    let g' : ℕ → G := fun r ↦ g ⟨r % k, Nat.mod_lt r hk_pos⟩
    have hstep_ex :
        ∀ (S : Finset (AddChar G ℂ)) (r : ℕ),
          ∃ S' : Finset (AddChar G ℂ), ∃ c : ℂ,
            S' ⊆ S ∧
            (∀ χ ∈ S \ S', 1 - c * χ (g' r) = 0) ∧
            (S.Nonempty → 1 ≤ (S \ S').card ∧ S.card ≤ m * (S \ S').card) := by
      intro S r
      by_cases hS : S.Nonempty
      · obtain ⟨χ₀, hχ₀⟩ := hS
        have hU_ne : U.Nonempty := ⟨χ₀ (g' r), hchar_mem_U χ₀ (g' r)⟩
        let fiber : ℂ → Finset (AddChar G ℂ) := fun ζ ↦ S.filter fun χ ↦ χ (g' r) = ζ
        obtain ⟨ζ₀, hζ₀U, hζ₀_max⟩ := Finset.exists_max_image U (fun ζ ↦ (fiber ζ).card) hU_ne
        have hζ₀_ne : ζ₀ ≠ 0 := by
          intro h0
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne] at hζ₀U
          simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one, h0, zero_pow hm_ne0] at hζ₀U
          norm_num at hζ₀U
        have hcov : S ⊆ U.biUnion fiber := by
          intro χ hχ
          exact Finset.mem_biUnion.mpr
            ⟨χ (g' r), hchar_mem_U χ (g' r), Finset.mem_filter.mpr ⟨hχ, rfl⟩⟩
        have hcard_le : S.card ≤ m * (fiber ζ₀).card := by
          calc S.card ≤ (U.biUnion fiber).card := Finset.card_le_card hcov
            _ ≤ ∑ ζ ∈ U, (fiber ζ).card := Finset.card_biUnion_le
            _ ≤ ∑ _ζ ∈ U, (fiber ζ₀).card := Finset.sum_le_sum hζ₀_max
            _ = U.card * (fiber ζ₀).card := by simp
            _ ≤ m * (fiber ζ₀).card := Nat.mul_le_mul_right _ hU_card
        have hfib_sub : fiber ζ₀ ⊆ S := Finset.filter_subset _ _
        have hsdiff_eq : S \ (S \ fiber ζ₀) = fiber ζ₀ := Finset.sdiff_sdiff_eq_self hfib_sub
        refine ⟨S \ fiber ζ₀, ζ₀⁻¹, Finset.sdiff_subset, ?_, fun hSne ↦ ?_⟩
        · intro χ hχ
          rw [hsdiff_eq] at hχ
          have hval : χ (g' r) = ζ₀ := (Finset.mem_filter.mp hχ).2
          rw [hval, inv_mul_cancel₀ hζ₀_ne, sub_self]
        · rw [hsdiff_eq]
          refine ⟨?_, hcard_le⟩
          by_contra h0
          have hfib0 : (fiber ζ₀).card = 0 := by omega
          rw [hfib0, mul_zero] at hcard_le
          have hScard := hSne.card_pos
          omega
      · exact ⟨∅, 0, Finset.empty_subset S,
          fun _ hχ ↦ absurd (Finset.mem_sdiff.mp hχ).1 (fun hmem ↦ hS ⟨_, hmem⟩),
          fun h ↦ absurd h hS⟩
    choose nextS nextC hnext_sub hnext_ann hnext_card using hstep_ex
    let state : ℕ → Finset (AddChar G ℂ) × (ℕ → ℂ) :=
      Nat.rec ((Finset.univ : Finset (AddChar G ℂ)).erase 0, fun _ ↦ 0)
        fun r prev ↦ (nextS prev.1 r, Function.update prev.2 r (nextC prev.1 r))
    have hzero_not_mem : ∀ r : ℕ, (0 : AddChar G ℂ) ∉ (state r).1 := by
      intro r
      induction r with
      | zero => simp [state]
      | succ r ih =>
        intro hmem
        exact ih (hnext_sub _ r hmem)
    have hprod_ann :
        ∀ (r : ℕ) (χ : AddChar G ℂ), χ ≠ 0 → χ ∉ (state r).1 →
          ∏ j ∈ Finset.range r, (1 - (state r).2 j * χ (g' j)) = 0 := by
      intro r
      induction r with
      | zero =>
        intro χ hχ0 hnot
        exfalso
        apply hnot
        simp [state, hχ0]
      | succ r ih =>
        intro χ hχ0 hnot
        rw [Finset.prod_range_succ]
        have hpref :
            ∏ j ∈ Finset.range r, (1 - (state (r + 1)).2 j * χ (g' j)) =
              ∏ j ∈ Finset.range r, (1 - (state r).2 j * χ (g' j)) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjr : j ≠ r := (Finset.mem_range.mp hj).ne
          simp [state, Function.update_of_ne hjr]
        rw [hpref]
        by_cases hmemr : χ ∈ (state r).1
        · have hsdiff : χ ∈ (state r).1 \ nextS (state r).1 r :=
            Finset.mem_sdiff.mpr ⟨hmemr, hnot⟩
          have hann := hnext_ann (state r).1 r χ hsdiff
          have hlast : (state (r + 1)).2 r = nextC (state r).1 r := by
            simp [state]
          rw [hlast, hann, mul_zero]
        · rw [ih χ hχ0 hmemr, zero_mul]
    have hnonempty_lt : ∀ r : ℕ, r < k → (state r).1.Nonempty := by
      intro r hr
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      let c : ℕ → ℂ := (state r).2
      let w : G → ℂ := fun x ↦
        ∑ I ∈ (Finset.range r).powerset,
          (∏ j ∈ I, (-c j)) * (if ∑ j ∈ I, g' j = x then (1 : ℂ) else 0)
      have hchar_sum_prod :
          ∀ (χ : AddChar G ℂ) (I : Finset ℕ), χ (∑ j ∈ I, g' j) = ∏ j ∈ I, χ (g' j) := by
        intro χ I
        induction I using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
      have hchar_eval :
          ∀ χ : AddChar G ℂ,
            ∑ x : G, χ x * w x = ∏ j ∈ Finset.range r, (1 - c j * χ (g' j)) := by
        intro χ
        have h1 :
            ∑ x : G, χ x * w x =
              ∑ I ∈ (Finset.range r).powerset, (∏ j ∈ I, (-c j)) * χ (∑ j ∈ I, g' j) := by
          simp_rw [w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          have hinner :
              ∑ x : G, χ x * ((∏ j ∈ I, (-c j)) * (if ∑ j ∈ I, g' j = x then (1 : ℂ) else 0)) =
                (∏ j ∈ I, (-c j)) * χ (∑ j ∈ I, g' j) := by
            rw [Finset.sum_eq_single (∑ j ∈ I, g' j)]
            · simp [mul_comm]
            · intro x _ hx
              simp [hx.symm]
            · intro hnot
              exact absurd (Finset.mem_univ _) hnot
          exact hinner
        rw [h1]
        have h2 :
            ∏ j ∈ Finset.range r, (1 - c j * χ (g' j)) =
              ∑ I ∈ (Finset.range r).powerset, ∏ j ∈ I, (-c j * χ (g' j)) := by
          have hexp :
              ∏ j ∈ Finset.range r, ((-c j * χ (g' j)) + 1) =
                ∑ I ∈ (Finset.range r).powerset,
                  (∏ j ∈ I, (-c j * χ (g' j))) * (∏ _j ∈ Finset.range r \ I, (1 : ℂ)) :=
            Finset.prod_add (fun j ↦ -c j * χ (g' j)) (fun _ ↦ (1 : ℂ)) (Finset.range r)
          simpa [sub_eq_add_neg, add_comm] using hexp
        rw [h2]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.prod_mul_distrib, hchar_sum_prod]
      have horth : ∀ y : G, (Fintype.card G : ℂ) * w y = ∑ x : G, w x := by
        intro y
        have hshift :
            ∑ χ : AddChar G ℂ, ∑ x : G, χ (x - y) * w x =
              ∑ χ : AddChar G ℂ, (χ y)⁻¹ * ∑ x : G, χ x * w x := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
          ring
        have hshift_val : ∑ χ : AddChar G ℂ, ∑ x : G, χ (x - y) * w x = ∑ x : G, w x := by
          rw [hshift, Finset.sum_eq_single (0 : AddChar G ℂ)]
          · simp
          · intro χ _ hχ0
            rw [hchar_eval χ, hprod_ann r χ hχ0 (by rw [hemp]; exact Finset.notMem_empty χ),
              mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        rw [Finset.sum_comm] at hshift_val
        have hinner_orth :
            ∀ x : G, (∑ χ : AddChar G ℂ, χ (x - y) * w x) =
              if x = y then (Fintype.card G : ℂ) * w y else 0 := by
          intro x
          rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
          split_ifs with hxy
          · subst hxy; rfl
          · simp
        simp_rw [hinner_orth] at hshift_val
        simpa using hshift_val
      have hw0 : w 0 = 1 := by
        dsimp [w]
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro I hI hIne
          have hIne' : I.Nonempty := Finset.ne_empty_iff_nonempty.mp hIne
          have hI_sub : I ⊆ Finset.range r := Finset.mem_powerset.mp hI
          have hsum_ne : ∑ j ∈ I, g' j ≠ 0 := by
            let J : Finset (Fin k) := I.attach.image fun j ↦
              ⟨j.val, lt_trans (Finset.mem_range.mp (hI_sub j.property)) hr⟩
            have hJ_ne : J.Nonempty := by
              obtain ⟨j, hj⟩ := hIne'
              exact ⟨⟨j, lt_trans (Finset.mem_range.mp (hI_sub hj)) hr⟩,
                Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
            have hJ_sum : ∑ i ∈ J, g i = ∑ j ∈ I, g' j := by
              rw [Finset.sum_image]
              · refine (Finset.sum_attach I (fun j ↦ g' j)).symm ▸
                  Finset.sum_congr rfl fun j _ ↦ ?_
                have hjk : j.val < k := lt_trans (Finset.mem_range.mp (hI_sub j.property)) hr
                simp [g', Nat.mod_eq_of_lt hjk]
              · intro a _ b _ hab
                exact Subtype.ext (congrArg Fin.val hab)
            rw [← hJ_sum]
            exact AddCommMonoid.isZeroSumFree_iff.mp hg J hJ_ne
          simp [hsum_ne]
        · intro hnot
          exact absurd (Finset.empty_mem_powerset _) hnot
      have hw_neg : w (-g ⟨r, hr⟩) = 0 := by
        dsimp [w]
        refine Finset.sum_eq_zero fun I hI ↦ ?_
        have hI_sub : I ⊆ Finset.range r := Finset.mem_powerset.mp hI
        have hsum_ne : ∑ j ∈ I, g' j ≠ -g ⟨r, hr⟩ := by
          intro heq
          let J₀ : Finset (Fin k) := I.attach.image fun j ↦
            ⟨j.val, lt_trans (Finset.mem_range.mp (hI_sub j.property)) hr⟩
          have hr_not : ⟨r, hr⟩ ∉ J₀ := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, _, hjeq⟩
            have hjr := Finset.mem_range.mp (hI_sub j.property)
            have : j.val = r := congrArg Fin.val hjeq
            omega
          let J : Finset (Fin k) := insert ⟨r, hr⟩ J₀
          have hJ_ne : J.Nonempty := ⟨⟨r, hr⟩, Finset.mem_insert_self _ _⟩
          have hJ₀_sum : ∑ i ∈ J₀, g i = ∑ j ∈ I, g' j := by
            rw [Finset.sum_image]
            · refine (Finset.sum_attach I (fun j ↦ g' j)).symm ▸
                Finset.sum_congr rfl fun j _ ↦ ?_
              have hjk : j.val < k := lt_trans (Finset.mem_range.mp (hI_sub j.property)) hr
              simp [g', Nat.mod_eq_of_lt hjk]
            · intro a _ b _ hab
              exact Subtype.ext (congrArg Fin.val hab)
          have hJ_sum : ∑ i ∈ J, g i = 0 := by
            rw [Finset.sum_insert hr_not, hJ₀_sum, heq, add_neg_cancel]
          exact AddCommMonoid.isZeroSumFree_iff.mp hg J hJ_ne hJ_sum
        simp [hsum_ne]
      have hcard_eq : (Fintype.card G : ℂ) * 1 = (Fintype.card G : ℂ) * 0 := by
        rw [← hw0, ← hw_neg, horth 0, horth (-g ⟨r, hr⟩)]
      simp at hcard_eq
    have hpot_step :
        ∀ r : ℕ, r + 1 < k →
          harmonicPotential m ((state (r + 1)).1.card) + (m : ℝ) ≤
            harmonicPotential m ((state r).1.card) := by
      intro r hr1
      have hSr_ne : (state r).1.Nonempty := hnonempty_lt r (by omega)
      have hSr1_ne : (state (r + 1)).1.Nonempty := hnonempty_lt (r + 1) hr1
      have hsub : (state (r + 1)).1 ⊆ (state r).1 := hnext_sub _ r
      have hcard_diff :
          ((state r).1 \ (state (r + 1)).1).card = (state r).1.card - (state (r + 1)).1.card :=
        Finset.card_sdiff_of_subset hsub
      have hcard_bound := (hnext_card (state r).1 r hSr_ne).2
      rw [hcard_diff] at hcard_bound
      exact harmonicPotential_step hm_pos hSr_ne.card_pos hSr1_ne.card_pos hcard_bound
    have hpot_ind :
        ∀ r : ℕ, r < k →
          harmonicPotential m ((state r).1.card) + (r : ℝ) * (m : ℝ) ≤
            harmonicPotential m ((state 0).1.card) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr1
        have h1 := ih (by omega)
        have h2 := hpot_step r hr1
        push_cast
        linarith
    have hlast := hpot_ind (k - 1) (by omega)
    have hS_last_ge1 : 1 ≤ (state (k - 1)).1.card := (hnonempty_lt (k - 1) (by omega)).card_pos
    have hpot_last_ge : (m : ℝ) ≤ harmonicPotential m ((state (k - 1)).1.card) := by
      rw [← harmonicPotential_one hm_pos, harmonicPotential, harmonicPotential]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hS_last_ge1)
        fun _ _ _ ↦ by positivity
    have hS0_card : (state 0).1.card = m * q - 1 := by
      have hmem0 : (0 : AddChar G ℂ) ∈ (Finset.univ : Finset (AddChar G ℂ)) := Finset.mem_univ _
      dsimp [state]
      rw [Finset.card_erase_of_mem hmem0, Finset.card_univ, AddChar.card_eq,
        ← Nat.card_eq_fintype_card, hmq_eq]
    have hpot0 :
        harmonicPotential m ((state 0).1.card) =
          (m : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) - (m : ℝ) / (q : ℝ) := by
      rw [hS0_card, harmonicPotential_mul_sub_one hm_pos hq_pos]
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    have hcomb :
        (k : ℝ) * (m : ℝ) ≤
          (m : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) - (m : ℝ) / (q : ℝ) := by
      have h1 : (k : ℝ) * (m : ℝ) = ((k - 1 : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
        rw [← hk_cast]; ring
      linarith
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rw [← mul_le_mul_iff_of_pos_left hmR_pos]
    calc (m : ℝ) * (k : ℝ) = (k : ℝ) * (m : ℝ) := mul_comm _ _
      _ ≤ (m : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) - (m : ℝ) / (q : ℝ) := hcomb
      _ = (m : ℝ) *
            ((m : ℝ) * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) - (1 : ℝ) / (q : ℝ)) := by
          ring

private lemma harmonic_sum_gap_three_le {q : ℕ} (hq : 3 ≤ q) :
    (1 / 4 : ℝ) ≤ 1 + Real.log (q : ℝ) - ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base =>
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc3]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_one, div_one,
      Nat.cast_ofNat]
    have hlog3 : (13 / 12 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hexp1 : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by
        linarith [Real.exp_one_lt_d9]
      have h13 : (Real.exp (13 / 12 : ℝ)) ^ 12 ≤ (3 : ℝ) ^ 12 := by
        calc (Real.exp (13 / 12 : ℝ)) ^ 12
            = Real.exp ((12 : ℕ) * (13 / 12 : ℝ)) := (Real.exp_natCast_mul _ _).symm
          _ = Real.exp ((13 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 13 := Real.exp_natCast_mul 13 1
          _ ≤ (27182818286 / 10000000000 : ℝ) ^ 13 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 13
          _ ≤ (3 : ℝ) ^ 12 := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h13
    linarith
  | succ q hq ih =>
    have hsplit : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : q + 1 ∉ Finset.Icc 1 q := by
      simp only [Finset.mem_Icc]
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ Real.log ((q + 1 : ℕ) : ℝ) - Real.log (q : ℝ) := by
      have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hq1_pos hq_pos)
      rw [inv_div, Real.log_div hq1_pos.ne' hq_pos.ne'] at h2
      have hsub2 : 1 - (q : ℝ) / ((q + 1 : ℕ) : ℝ) = (1 : ℝ) / ((q + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hq1_pos.ne']; ring
      linarith
    rw [hsplit, Finset.sum_insert hnot]
    linarith

private lemma davenportConstant_lt_of_prime_exponent_not_isAddCyclic
    {p : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G] [Finite G]
    (hm : AddMonoid.exponent G = p) (hnc : ¬ IsAddCyclic G)
    (hlog : (p - 1 : ℝ) < (p : ℝ) * Real.log (p : ℝ)) :
    (davenportConstant G : ℝ) <
      (AddMonoid.exponent G : ℝ) *
        (1 + Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPGroup : IsAddPGroup p G := by
    intro x
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
      ((hm ▸ addOrderOf_dvd_exponent' x : addOrderOf x ∣ p) |>.trans (dvd_pow_self p one_ne_zero))
    exact ⟨k, hk ▸ addOrderOf_nsmul_eq_zero x⟩
  set d := TauCeti.AddCommGroup.invariantFactors G
  have hr_ge2 : 2 ≤ d.length := by
    by_contra hlt
    rcases hEq : TauCeti.AddCommGroup.invariantFactors G with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · have : Subsingleton G := TauCeti.AddCommGroup.invariantFactors_eq_nil_iff.mp hEq
      exact hnc inferInstance
    · have h1 := TauCeti.AddCommGroup.prod_invariantFactors (A := G)
      have h2 := TauCeti.AddCommGroup.getLast_invariantFactors (A := G) (by simp [hEq])
      simp only [hEq, List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton] at h1 h2
      exact hnc (IsAddCyclic.of_exponent_eq_card (h2.symm.trans h1))
    · simp [d, hEq] at hlt
  have hd_pw : List.Pairwise (· ∣ ·) d :=
    TauCeti.AddCommGroup.pairwise_dvd_invariantFactors (A := G)
  have hd_ne : d ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hd_eq_p : ∀ i : Fin d.length, d[i] = p := by
    intro i
    have hdvd_last : d[i] ∣ d.getLast hd_ne := by
      rw [List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with hi_eq | hi_lt
      · simp [hi_eq]
      · exact List.pairwise_iff_getElem.mp hd_pw i (d.length - 1) i.isLt (by omega) hi_lt
    rw [TauCeti.AddCommGroup.getLast_invariantFactors hd_ne, hm] at hdvd_last
    have hgt1 : 1 < d[i] :=
      TauCeti.AddCommGroup.one_lt_of_mem_invariantFactors (List.getElem_mem i.isLt)
    exact (hp.eq_one_or_self_of_dvd d[i] hdvd_last).resolve_left (by omega)
  have hdi : ∀ (i : ℕ) (hi : i < d.length), d[i] = p := fun i hi ↦ hd_eq_p ⟨i, hi⟩
  have hD_eq : davenportConstant G = 1 + d.length * (p - 1) := by
    have hmap_rep : d.map (fun x ↦ x - 1) = List.replicate d.length (p - 1) :=
      List.ext_getElem (by simp) fun i hi1 _ ↦ by
        have hi' : i < d.length := by simpa using hi1
        rw [List.getElem_map, List.getElem_replicate, hdi i hi']
    rw [IsAddPGroup.davenportConstant_eq_invariantFactorDavenportBound hp hPGroup,
      invariantFactorDavenportBound_def]
    change 1 + (d.map (fun x ↦ x - 1)).sum = 1 + d.length * (p - 1)
    rw [hmap_rep, List.sum_replicate, smul_eq_mul]
  have hcard_eq : Nat.card G = p ^ d.length := by
    have hd_rep : d = List.replicate d.length p :=
      List.ext_getElem (by simp) fun i hi1 _ ↦ by
        rw [List.getElem_replicate, hdi i hi1]
    rw [← TauCeti.AddCommGroup.prod_invariantFactors (A := G)]
    change d.prod = p ^ d.length
    conv_lhs => rw [hd_rep]
    rw [List.prod_replicate]
  rw [hm, hD_eq, hcard_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow_div : ((p ^ d.length : ℕ) : ℝ) / (p : ℝ) = (p : ℝ) ^ (d.length - 1) := by
    have hpow_split : p ^ d.length = p * p ^ (d.length - 1) := by
      conv_lhs => rw [show d.length = (d.length - 1) + 1 by omega, pow_succ']
    rw [hpow_split, Nat.cast_mul, mul_div_cancel_left₀ _ hp_pos.ne', Nat.cast_pow]
  rw [hpow_div, Real.log_pow]
  have hp1 : 1 ≤ p := hp.pos
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hr_sub : ((d.length - 1 : ℕ) : ℝ) = (d.length : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  push_cast
  rw [hp_sub, hr_sub]
  have hr_sub_pos : (0 : ℝ) < (d.length : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d.length : ℝ) := by exact_mod_cast hr_ge2
    linarith
  nlinarith

/-- **Strict non-cyclic exponent-logarithm bound (van Emde Boas--Kruyswijk 1969, Theorem 2 /
Meshulam 1990, Theorem 1)**: if a finite additive abelian group $G$ is not cyclic, then
\[
  D(G) < \exp(G)\,\Bigl(1 + \log\frac{|G|}{\exp(G)}\Bigr).
\] -/
theorem davenportConstant_lt_exponent_mul_one_add_log_of_not_isAddCyclic
    (G : Type*) [AddCommGroup G] [Finite G] (hnc : ¬ IsAddCyclic G) :
    (davenportConstant G : ℝ) <
      (AddMonoid.exponent G : ℝ) *
        (1 + Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ))) := by
  set m := AddMonoid.exponent G
  set n := Nat.card G
  set q := n / m
  have hm_dvd : m ∣ n := AddGroup.exponent_dvd_nat_card
  have hn_pos : 0 < n := Nat.card_pos
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd hn_pos
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hn_pos hm_dvd) hm_pos
  have hmq_eq : m * q = n := Nat.mul_div_cancel' hm_dvd
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    have hmn : m = n := by
      have : m * 1 = n := hq1 ▸ hmq_eq
      omega
    exact hnc (IsAddCyclic.of_exponent_eq_card hmn)
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hall0 : ∀ x : G, x = 0 := fun x ↦ by
      obtain ⟨c, hc⟩ := addOrderOf_dvd_exponent' x
      have hm_eq : m = addOrderOf x * c := hc
      rw [hm1] at hm_eq
      have hord1 : addOrderOf x = 1 := Nat.dvd_one.mp (hm_eq ▸ dvd_mul_right _ _)
      simpa [hord1] using addOrderOf_nsmul_eq_zero x
    exact hnc ⟨0, fun x ↦ ⟨0, by simp [hall0 x]⟩⟩
  by_cases hm2 : m = 2
  · have hlog2 : (2 - 1 : ℝ) < (2 : ℝ) * Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    exact davenportConstant_lt_of_prime_exponent_not_isAddCyclic Nat.prime_two hm2 hnc
      (by simpa using hlog2)
  · by_cases hm3 : m = 3
    · have hlog3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      exact davenportConstant_lt_of_prime_exponent_not_isAddCyclic Nat.prime_three hm3 hnc
        (by norm_num; linarith)
    · have hm_ge4 : 4 ≤ m := by omega
      have hdiv_eq : (n : ℝ) / (m : ℝ) = (q : ℝ) := by
        have hcast : (m : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hmq_eq
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        rw [← hcast, mul_div_cancel_left₀ _ hmR.ne']
      rw [hdiv_eq]
      by_cases hq2 : q = 2
      · have holson : 4 * davenportConstant G ≤ 3 * n :=
          four_mul_davenportConstant_le_three_mul_card_of_not_isAddCyclic hnc
        have hn2m : n = 2 * m := by
          have : m * 2 = n := hq2 ▸ hmq_eq
          linarith
        have hD_le : (davenportConstant G : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
          have hcast : (4 : ℝ) * (davenportConstant G : ℝ) ≤ (3 : ℝ) * ((2 * m : ℕ) : ℝ) := by
            exact_mod_cast (hn2m ▸ holson)
          push_cast at hcast
          linarith
        rw [hq2]
        push_cast
        have hlog2 := Real.log_two_gt_d9
        have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        nlinarith
      · have hq_ge3 : 3 ≤ q := by omega
        obtain ⟨g, hg⟩ := exists_isZeroSumFree_davenportConstant_sub_one G
        have hk_bound := zeroSumFree_length_le_harmonic_sub hg
        have hD_pos : 1 ≤ davenportConstant G := one_le_davenportConstant G
        have hk_cast : ((davenportConstant G - 1 : ℕ) : ℝ) = (davenportConstant G : ℝ) - 1 := by
          rw [Nat.cast_sub hD_pos, Nat.cast_one]
        rw [hk_cast] at hk_bound
        change (davenportConstant G : ℝ) - 1 ≤
          (m : ℝ) * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) - (1 : ℝ) / (q : ℝ) at hk_bound
        have hgap := harmonic_sum_gap_three_le hq_ge3
        have hm_ge4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
        have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        have hinv_pos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) := by positivity
        nlinarith

/-- **van Emde Boas--Kruyswijk / Meshulam exponent-logarithm bound (1969 / 1990)**:
for every finite additive abelian group $G$,
\[
  D(G) \le \exp(G)\,\Bigl(1 + \log\frac{|G|}{\exp(G)}\Bigr).
\] -/
theorem davenportConstant_le_exponent_mul_one_add_log (G : Type*) [AddCommGroup G] [Finite G] :
    (davenportConstant G : ℝ) ≤
      (AddMonoid.exponent G : ℝ) *
        (1 + Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ))) := by
  by_cases hcyc : IsAddCyclic G
  · have : IsAddCyclic G := hcyc
    obtain ⟨g, hg⟩ := hcyc
    have hD : davenportConstant G = Nat.card G := IsAddCyclic.davenportConstant_eq_card G
    have hm_dvd : AddMonoid.exponent G ∣ Nat.card G := AddGroup.exponent_dvd_nat_card
    have hn_dvd : Nat.card G ∣ AddMonoid.exponent G := by
      have htop : AddSubgroup.zmultiples g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
      have hcard_eq : Nat.card G = addOrderOf g := by
        rw [← Nat.card_zmultiples g, htop]
        exact Nat.card_congr AddSubgroup.topEquiv.symm.toEquiv
      rw [hcard_eq]
      exact addOrderOf_dvd_exponent' g
    have hmn : AddMonoid.exponent G = Nat.card G := Nat.dvd_antisymm hm_dvd hn_dvd
    have hn_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [hD, hmn, div_self hn_pos.ne', Real.log_one]
    ring_nf
    exact le_rfl
  · exact (davenportConstant_lt_exponent_mul_one_add_log_of_not_isAddCyclic G hcyc).le

end ExponentLogBound

end AddCommGroup

namespace CommGroup

section ExponentLogBound

/-- Multiplicative van Emde Boas--Kruyswijk / Meshulam exponent-logarithm bound:
for every finite commutative group $G$,
$D(G) \le \exp(G)\,(1 + \log(|G| / \exp(G)))$. -/
theorem davenportConstant_le_exponent_mul_one_add_log (G : Type*) [CommGroup G] [Finite G] :
    (davenportConstant G : ℝ) ≤
      (Monoid.exponent G : ℝ) *
        (1 + Real.log ((Nat.card G : ℝ) / (Monoid.exponent G : ℝ))) := by
  rw [davenportConstant_def, ← AddMonoid.exponent_additive]
  exact AddCommGroup.davenportConstant_le_exponent_mul_one_add_log (Additive G)

/-- Multiplicative strict non-cyclic exponent-logarithm bound: if a finite commutative group $G$
is not cyclic, then $D(G) < \exp(G)\,(1 + \log(|G| / \exp(G)))$. -/
theorem davenportConstant_lt_exponent_mul_one_add_log_of_not_isCyclic
    (G : Type*) [CommGroup G] [Finite G] (hnc : ¬ IsCyclic G) :
    (davenportConstant G : ℝ) <
      (Monoid.exponent G : ℝ) *
        (1 + Real.log ((Nat.card G : ℝ) / (Monoid.exponent G : ℝ))) := by
  have hnc_add : ¬ IsAddCyclic (Additive G) := fun h ↦ hnc (isAddCyclic_additive_iff.mp h)
  rw [davenportConstant_def, ← AddMonoid.exponent_additive]
  exact AddCommGroup.davenportConstant_lt_exponent_mul_one_add_log_of_not_isAddCyclic
    (Additive G) hnc_add

end ExponentLogBound

end CommGroup

namespace ZMod

section UnitsDavenportBound

/-- Specialization of the van Emde Boas--Kruyswijk / Meshulam bound to
$(\mathbb{Z}/L\mathbb{Z})^\times$ for any natural number $L \ge 1$:
\[
  D\bigl((\mathbb{Z}/L\mathbb{Z})^\times\bigr) \le
    \lambda(L)\,\Bigl(1 + \log\frac{\varphi(L)}{\lambda(L)}\Bigr).
\] -/
theorem units_davenportConstant_le (L : ℕ) [NeZero L] :
    (CommGroup.davenportConstant (ZMod L)ˣ : ℝ) ≤
      (ArithmeticFunction.carmichael L : ℝ) *
        (1 + Real.log ((Nat.totient L : ℝ) / (ArithmeticFunction.carmichael L : ℝ))) := by
  have hexp : Monoid.exponent (ZMod L)ˣ = ArithmeticFunction.carmichael L :=
    (ArithmeticFunction.carmichael_eq_exponent' L).symm
  have hcard : Nat.card (ZMod L)ˣ = Nat.totient L := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [← hexp, ← hcard]
  exact CommGroup.davenportConstant_le_exponent_mul_one_add_log (ZMod L)ˣ

/-- Strict specialization to $(\mathbb{Z}/L\mathbb{Z})^\times$ whenever $\lambda(L) < \varphi(L)$
(equivalently, whenever $(\mathbb{Z}/L\mathbb{Z})^\times$ is not cyclic). -/
theorem units_davenportConstant_lt_of_carmichael_lt_totient (L : ℕ) [NeZero L]
    (hlt : ArithmeticFunction.carmichael L < Nat.totient L) :
    (CommGroup.davenportConstant (ZMod L)ˣ : ℝ) <
      (ArithmeticFunction.carmichael L : ℝ) *
        (1 + Real.log ((Nat.totient L : ℝ) / (ArithmeticFunction.carmichael L : ℝ))) := by
  have hexp : Monoid.exponent (ZMod L)ˣ = ArithmeticFunction.carmichael L :=
    (ArithmeticFunction.carmichael_eq_exponent' L).symm
  have hcard : Nat.card (ZMod L)ˣ = Nat.totient L := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hnc : ¬ IsCyclic (ZMod L)ˣ := by
    intro hcyc
    have heq : ArithmeticFunction.carmichael L = Nat.totient L :=
      (ArithmeticFunction.carmichael_eq_totient_iff_isCyclic L).mpr hcyc
    omega
  rw [← hexp, ← hcard]
  exact CommGroup.davenportConstant_lt_exponent_mul_one_add_log_of_not_isCyclic (ZMod L)ˣ hnc

/-- Cyclic sharpness witness at $L = 3$: $(\mathbb{Z}/3\mathbb{Z})^\times$ is cyclic of order $2$,
so equality $D((\mathbb{Z}/3\mathbb{Z})^\times) = 2 = \lambda(3)(1 + \log(\varphi(3)/\lambda(3)))$
holds. -/
theorem units_davenportConstant_three_eq :
    (CommGroup.davenportConstant (ZMod 3)ˣ : ℝ) =
      (ArithmeticFunction.carmichael 3 : ℝ) *
        (1 + Real.log ((Nat.totient 3 : ℝ) / (ArithmeticFunction.carmichael 3 : ℝ))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcyc : IsCyclic (ZMod 3)ˣ := inferInstance
  have hD : CommGroup.davenportConstant (ZMod 3)ˣ = 2 := by
    rw [@IsCyclic.davenportConstant_eq_card (ZMod 3)ˣ _ _ hcyc,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hlam : ArithmeticFunction.carmichael 3 = 2 := by
    rw [(ArithmeticFunction.carmichael_eq_totient_iff_isCyclic 3).mpr hcyc]
    decide
  have hphi : Nat.totient 3 = 2 := by decide
  rw [hD, hlam, hphi]
  norm_num

/-- Non-cyclic strict-inequality witness at $L = 8$: $\lambda(8) = 2 < 4 = \varphi(8)$, so
$D((\mathbb{Z}/8\mathbb{Z})^\times) < \lambda(8)(1 + \log(\varphi(8)/\lambda(8)))$. -/
theorem units_davenportConstant_eight_lt :
    (CommGroup.davenportConstant (ZMod 8)ˣ : ℝ) <
      (ArithmeticFunction.carmichael 8 : ℝ) *
        (1 + Real.log ((Nat.totient 8 : ℝ) / (ArithmeticFunction.carmichael 8 : ℝ))) := by
  refine units_davenportConstant_lt_of_carmichael_lt_totient 8 ?_
  rw [ArithmeticFunction.carmichael_eight]
  decide

end UnitsDavenportBound

end ZMod
