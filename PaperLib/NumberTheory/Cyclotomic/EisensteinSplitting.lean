module

public import Mathlib.Data.ZMod.Units
public import PaperLib.NumberTheory.Cyclotomic.HalfCyclotomic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Cyclotomic Splitting over $\mathbb{Q}(\omega_3)$ and Mod-3 Half-Cyclotomic Descent

Over the Eisenstein quadratic field $E = \mathbb{Q}(\omega_3)$ (`IsCyclotomicExtension {3} ℚ E`),
$\Phi_m(X)$ stays irreducible when $3 \nmid m$ and splits into two monic irreducible factors
$\Phi_{m,3}^1(X), \Phi_{m,3}^2(X) \in E[X]$ of degree $\varphi(m)/2$ when $3 \mid m$:

1. **Mod-3 coprime residue filtrations** (`Nat.coprimeModThree`, `ZMod.unitModThreeSubgroup`):
   partitions $\{k \in [1, m) : \gcd(k, m) = 1\}$ ($3 \mid m$) into $k \equiv 1, 2 \pmod 3$
   swapped by $k \mapsto m - k$, gives cardinalities $\varphi(m)/2$, the ternary shift partition
   for $9 \mid m$, and the index-$2$ subgroup `ZMod.unitModThreeSubgroup m hm3`.
2. **Cyclotomic irreducibility over $\mathbb{Q}(\omega_3)$**: proves $[E : \mathbb{Q}] = 2$
   (`IsCyclotomicExtension.finrank_eisenstein`), $\Phi_m$ is irreducible over $E$ iff $3 \nmid m$
   (`IsCyclotomicExtension.irreducible_cyclotomic_iff_not_three_dvd`), and conjugation/inversion
   for $3 \nmid m$ (`IsCyclotomicExtension.aeval_inv_eq_zero_of_not_three_dvd`).
3. **Half-cyclotomic factors and Galois descent**: defines `Polynomial.halfCyclotomicModThree`,
   the Eisenstein subfield `IsCyclotomicExtension.eisensteinSubfield` with fixing subgroup
   `ZMod.unitModThreeSubgroup`, and descends $\Phi_{m,3}^1, \Phi_{m,3}^2$ irreducibly to
   `Polynomial.halfCyclotomicModThreeLift`.
4. **Arbitrary Eisenstein transfer and witnesses**: transfers the splitting to any
   `[IsCyclotomicExtension {3} ℚ E]`, specializes to $\mathbb{Q}(e^{2\pi i/3}) \subseteq
   \mathbb{C}$, and verifies witnesses at $m = 4, 6, 9$.

## Main declarations

- `Nat.coprimeModThree`, `Nat.coprimeModThree_union_of_three_dvd`, `Nat.coprimeModThree_neg_equiv`,
  `Nat.card_coprimeModThree_one`, `Nat.card_coprimeModThree_two`,
  `Nat.coprimeModThree_eq_union_shift_of_nine_dvd`.
- `ZMod.unitModThreeSubgroup`, `ZMod.mem_unitModThreeSubgroup_iff_val_mod_three`,
  `ZMod.natCard_unitModThreeSubgroup`, `ZMod.index_unitModThreeSubgroup`.
- `IsCyclotomicExtension.finrank_eisenstein`,
  `IsCyclotomicExtension.irreducible_cyclotomic_iff_not_three_dvd`,
  `IsCyclotomicExtension.aeval_inv_eq_zero_of_not_three_dvd`.
- `Polynomial.halfCyclotomicModThree`, `IsCyclotomicExtension.eisensteinSubfield`,
  `IsCyclotomicExtension.mem_fixingSubgroup_eisensteinSubfield_iff`,
  `Polynomial.halfCyclotomicModThreeLift`, `Polynomial.irreducible_halfCyclotomicModThreeLift_one`,
  `Polynomial.irreducible_halfCyclotomicModThreeLift_two`.
- `IsCyclotomicExtension.exists_cyclotomic_split_eisenstein`,
  `IsCyclotomicExtension.aeval_pow_eq_zero_of_mem_coprimeModThree_one`,
  `Complex.aeval_pow_eq_zero_of_mem_coprimeModThree_one`,
  `Complex.aeval_inv_eq_zero_of_not_three_dvd`.

## References

* Monu Kadyan, Bikash Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs
  over abelian groups*, arXiv:2112.15438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Polynomial

private lemma pow_mod_eq_pow_of_pow_eq_one {K : Type*} [Monoid K] {m : ℕ} {ζ : K}
    (hζ : ζ ^ m = 1) (n : ℕ) : ζ ^ (n % m) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hζ, one_pow, one_mul]

namespace Nat

section CoprimeModThree

/-- The reduced residue class filtration $\{k \in [1, m) : \gcd(k, m) = 1 \text{ and } k \equiv r
\pmod 3\}$. -/
def coprimeModThree (m r : ℕ) : Finset ℕ :=
  (Finset.Ico 1 m).filter (fun k ↦ k.Coprime m ∧ k % 3 = r)

/-- Definitional unfolding of `Nat.coprimeModThree`. -/
theorem coprimeModThree_def (m r : ℕ) :
    coprimeModThree m r = (Finset.Ico 1 m).filter (fun k ↦ k.Coprime m ∧ k % 3 = r) := rfl

/-- Membership characterization for `Nat.coprimeModThree`. -/
@[simp, grind =]
theorem mem_coprimeModThree {m r k : ℕ} :
    k ∈ coprimeModThree m r ↔ 1 ≤ k ∧ k < m ∧ k.Coprime m ∧ k % 3 = r := by
  rw [coprimeModThree_def, Finset.mem_filter, Finset.mem_Ico]; tauto

/-- For $m > 0$, `Nat.coprimeModThree m r` equals the filter of `Finset.Icc 1 (m - 1)`. -/
theorem coprimeModThree_eq_Icc_filter {m : ℕ} (hm : 0 < m) (r : ℕ) :
    coprimeModThree m r = (Finset.Icc 1 (m - 1)).filter (fun k ↦ k.Coprime m ∧ k % 3 = r) := by
  ext k; simp only [mem_coprimeModThree, Finset.mem_filter, Finset.mem_Icc]; omega

/-- For $m \le 1$, `Nat.coprimeModThree m r` is empty. -/
theorem coprimeModThree_empty_of_le_one {m : ℕ} (hm : m ≤ 1) (r : ℕ) :
    coprimeModThree m r = ∅ := by
  ext k; simp only [mem_coprimeModThree, Finset.notMem_empty, iff_false]; omega

/-- At $m = 0$, `Nat.coprimeModThree 0 r = ∅`. -/
@[simp, grind =]
theorem coprimeModThree_zero (r : ℕ) : coprimeModThree 0 r = ∅ :=
  coprimeModThree_empty_of_le_one (by decide) r

/-- At $m = 1$, `Nat.coprimeModThree 1 r = ∅`. -/
@[simp, grind =]
theorem coprimeModThree_one (r : ℕ) : coprimeModThree 1 r = ∅ :=
  coprimeModThree_empty_of_le_one (by decide) r

/-- Distinct residue classes `r₁ ≠ r₂` yield disjoint filtrations. -/
theorem coprimeModThree_disjoint_of_ne {m r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) :
    Disjoint (coprimeModThree m r₁) (coprimeModThree m r₂) :=
  Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦
    hr ((mem_coprimeModThree.mp hk₁).2.2.2.symm.trans (mem_coprimeModThree.mp hk₂).2.2.2)

/-- `Nat.coprimeModThree m 1` and `Nat.coprimeModThree m 2` are disjoint. -/
theorem coprimeModThree_disjoint (m : ℕ) :
    Disjoint (coprimeModThree m 1) (coprimeModThree m 2) :=
  coprimeModThree_disjoint_of_ne (by decide)

/-- When $3 \mid m$, `Nat.coprimeModThree m 1` and `Nat.coprimeModThree m 2` partition
$\{k \in [1, m) : \gcd(k, m) = 1\}$. -/
theorem coprimeModThree_union_of_three_dvd {m : ℕ} (hm : 3 ∣ m) :
    coprimeModThree m 1 ∪ coprimeModThree m 2 = (Finset.Ico 1 m).filter (·.Coprime m) := by
  ext k; simp only [Finset.mem_union, mem_coprimeModThree, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, hcop⟩
    have hndvd : ¬ 3 ∣ k := fun hd ↦ by
      have h1' : 3 ∣ Nat.gcd k 3 := Nat.dvd_gcd hd (dvd_refl 3)
      rw [hcop.coprime_dvd_right hm] at h1'; omega
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by
      have := Nat.dvd_iff_mod_eq_zero.not.mp hndvd; omega) with hmod | hmod
    · exact Or.inl ⟨h1, h2, hcop, hmod⟩
    · exact Or.inr ⟨h1, h2, hcop, hmod⟩

private lemma sub_mem_coprimeModThree_aux {m r s k : ℕ} (hm3 : 3 ∣ m) (hrs : r + s = 3)
    (hr : 1 ≤ r) (hk : k ∈ coprimeModThree m r) : m - k ∈ coprimeModThree m s := by
  rcases mem_coprimeModThree.mp hk with ⟨hk1, hkm, hcop, hkmod⟩
  obtain ⟨q, rfl⟩ := hm3
  have hcop' : (3 * q - k).Coprime (3 * q) := Nat.coprime_of_dvd fun p hp hsub hm ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_right hsub).mp ((Nat.sub_add_cancel hkm.le).symm ▸ hm)) hm)
  have hdiv : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
  have hq : k / 3 < q := by omega
  have heq : 3 * q - k = 3 * (q - k / 3 - 1) + s := by omega
  have hmod : (3 * q - k) % 3 = s := by rw [heq, Nat.mul_add_mod]; omega
  exact mem_coprimeModThree.mpr ⟨by omega, by omega, hcop', hmod⟩

/-- When $3 \mid m$ and $k \in \mathrm{coprimeModThree}(m, 1)$,
$m - k \in \mathrm{coprimeModThree}(m, 2)$. -/
theorem sub_mem_coprimeModThree_two {m k : ℕ} (hm3 : 3 ∣ m) (hk : k ∈ coprimeModThree m 1) :
    m - k ∈ coprimeModThree m 2 :=
  sub_mem_coprimeModThree_aux hm3 rfl le_rfl hk

/-- When $3 \mid m$ and $k \in \mathrm{coprimeModThree}(m, 2)$,
$m - k \in \mathrm{coprimeModThree}(m, 1)$. -/
theorem sub_mem_coprimeModThree_one {m k : ℕ} (hm3 : 3 ∣ m) (hk : k ∈ coprimeModThree m 2) :
    m - k ∈ coprimeModThree m 1 :=
  sub_mem_coprimeModThree_aux hm3 rfl (by decide) hk

/-- For $3 \mid m$, conjugation $k \mapsto m - k$ maps `Nat.coprimeModThree m 1` bijectively onto
`Nat.coprimeModThree m 2`. -/
theorem coprimeModThree_neg_equiv {m : ℕ} (hm3 : 3 ∣ m) :
    Set.BijOn (fun k ↦ m - k) ↑(coprimeModThree m 1) ↑(coprimeModThree m 2) := by
  refine ⟨fun k hk ↦ sub_mem_coprimeModThree_two hm3 hk, fun k₁ hk₁ k₂ hk₂ heq ↦ ?_,
    fun y hy ↦ ⟨m - y, sub_mem_coprimeModThree_one hm3 hy, ?_⟩⟩
  · have h1 := (mem_coprimeModThree.mp hk₁).2.1
    have h2 := (mem_coprimeModThree.mp hk₂).2.1
    dsimp only at heq; omega
  · have hy_lt := (mem_coprimeModThree.mp hy).2.1; dsimp only; omega

/-- For $3 \mid m$, the image of `Nat.coprimeModThree m 1` under $k \mapsto m - k$ equals
`Nat.coprimeModThree m 2`. -/
theorem image_sub_coprimeModThree_one {m : ℕ} (hm3 : 3 ∣ m) :
    (coprimeModThree m 1).image (fun k ↦ m - k) = coprimeModThree m 2 := by
  rw [← Finset.coe_inj, Finset.coe_image]; exact (coprimeModThree_neg_equiv hm3).image_eq

/-- Bundled involution equivalence between `Nat.coprimeModThree m 1` and
`Nat.coprimeModThree m 2` given by $k \mapsto m - k$ when $3 \mid m$. -/
def coprimeModThreeNegEquiv {m : ℕ} (hm3 : 3 ∣ m) :
    coprimeModThree m 1 ≃ coprimeModThree m 2 where
  toFun k := ⟨m - k.val, sub_mem_coprimeModThree_two hm3 k.property⟩
  invFun k := ⟨m - k.val, sub_mem_coprimeModThree_one hm3 k.property⟩
  left_inv k := by ext; have hk := (mem_coprimeModThree.mp k.property).2.1; dsimp only; omega
  right_inv k := by ext; have hk := (mem_coprimeModThree.mp k.property).2.1; dsimp only; omega

/-- Forward evaluation of `Nat.coprimeModThreeNegEquiv`. -/
@[simp, grind =]
theorem coe_coprimeModThreeNegEquiv_apply {m : ℕ} (hm3 : 3 ∣ m) (k : coprimeModThree m 1) :
    (coprimeModThreeNegEquiv hm3 k : ℕ) = m - k := rfl

/-- Inverse evaluation of `Nat.coprimeModThreeNegEquiv`. -/
@[simp, grind =]
theorem coe_coprimeModThreeNegEquiv_symm_apply {m : ℕ} (hm3 : 3 ∣ m) (k : coprimeModThree m 2) :
    ((coprimeModThreeNegEquiv hm3).symm k : ℕ) = m - k := rfl

private lemma card_coprimeModThree_one_eq_two {m : ℕ} (hm3 : 3 ∣ m) :
    #(coprimeModThree m 1) = #(coprimeModThree m 2) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (coprimeModThreeNegEquiv hm3)

private lemma card_coprimeModThree_one_add_two {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) :
    #(coprimeModThree m 1) + #(coprimeModThree m 2) = m.totient := by
  have hm1 : 1 < m := (Nat.le_of_dvd hm0 hm3).trans_lt' (by decide)
  have hIco : (Finset.Ico 1 m).filter (·.Coprime m) = (Finset.range m).filter (m.Coprime ·) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    refine ⟨fun ⟨⟨_, hkm⟩, hcop⟩ ↦ ⟨hkm, hcop.symm⟩, fun ⟨hkm, hcop⟩ ↦ ⟨⟨?_, hkm⟩, hcop.symm⟩⟩
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'; rw [Nat.coprime_zero_right] at hcop; omega
  rw [← Finset.card_union_of_disjoint (coprimeModThree_disjoint m),
    coprimeModThree_union_of_three_dvd hm3, hIco, ← Nat.totient_eq_card_coprime]

/-- When $3 \mid m$, the Euler totient $\varphi(m)$ is even. -/
theorem two_dvd_totient_of_three_dvd {m : ℕ} (hm : 3 ∣ m) : 2 ∣ m.totient := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have h12 := card_coprimeModThree_one_eq_two hm
  have hsum := card_coprimeModThree_one_add_two hm0 hm
  exact ⟨#(coprimeModThree m 1), by omega⟩

/-- For $m > 0$ with $3 \mid m$, `Nat.coprimeModThree m 1` has cardinality $\varphi(m)/2$. -/
theorem card_coprimeModThree_one {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) :
    #(coprimeModThree m 1) = m.totient / 2 := by
  have h12 := card_coprimeModThree_one_eq_two hm3
  have hsum := card_coprimeModThree_one_add_two hm0 hm3; omega

/-- For $m > 0$ with $3 \mid m$, `Nat.coprimeModThree m 2` has cardinality $\varphi(m)/2$. -/
theorem card_coprimeModThree_two {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) :
    #(coprimeModThree m 2) = m.totient / 2 := by
  rw [← card_coprimeModThree_one_eq_two hm3, card_coprimeModThree_one hm0 hm3]

/-- For $m > 0$ with $3 \mid m$, $1 \in \mathrm{coprimeModThree}(m, 1)$. -/
theorem one_mem_coprimeModThree_one {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) :
    1 ∈ coprimeModThree m 1 := by
  have hm1 : 1 < m := (Nat.le_of_dvd hm0 hm3).trans_lt' (by decide)
  exact mem_coprimeModThree.mpr ⟨le_rfl, hm1, Nat.coprime_one_left m, by decide⟩

/-- For $m > 0$ with $3 \mid m$, $m - 1 \in \mathrm{coprimeModThree}(m, 2)$. -/
theorem sub_one_mem_coprimeModThree_two {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) :
    m - 1 ∈ coprimeModThree m 2 :=
  sub_mem_coprimeModThree_two hm3 (one_mem_coprimeModThree_one hm0 hm3)

private lemma coprime_add_mul_iff_of_nine_dvd {t : ℕ} (a j : ℕ) :
    (a + j * (3 * t)).Coprime (9 * t) ↔ a.Coprime (3 * t) := by
  have h3t : (a + j * (3 * t)).Coprime (3 * t) ↔ a.Coprime (3 * t) := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.add_mul_mod_self_right,
      ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
  rw [show 9 * t = 3 * (3 * t) by ring]
  refine ⟨fun h ↦ h3t.mp (h.coprime_dvd_right (dvd_mul_left _ 3)), fun h ↦ ?_⟩
  have h' : (a + j * (3 * t)).Coprime (3 * t) := h3t.mpr h
  exact (h'.coprime_dvd_right (dvd_mul_right 3 t)).mul_right h'

private lemma add_mul_mod_three_of_three_mul (t a j : ℕ) : (a + j * (3 * t)) % 3 = a % 3 := by
  rw [Nat.add_mod, Nat.mul_mod, show (3 * t) % 3 = 0 by omega, mul_zero, Nat.zero_mod,
    add_zero, Nat.mod_mod]

/-- For any $d$, `coprimeModThree d r` and its shift by $d$ are disjoint. -/
theorem disjoint_coprimeModThree_shift_one (d r : ℕ) :
    Disjoint (coprimeModThree d r) ((coprimeModThree d r).image (· + d)) := by
  refine Finset.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
  rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
  have := (mem_coprimeModThree.mp hx0).2.1; omega

/-- For any $d$, `coprimeModThree d r` and its shift by $2d$ are disjoint. -/
theorem disjoint_coprimeModThree_shift_two (d r : ℕ) :
    Disjoint (coprimeModThree d r) ((coprimeModThree d r).image (· + 2 * d)) := by
  refine Finset.disjoint_left.mpr fun x hx0 hx2 ↦ ?_
  rcases Finset.mem_image.mp hx2 with ⟨_, _, rfl⟩
  have := (mem_coprimeModThree.mp hx0).2.1; omega

/-- For any $d$, the shifts of `coprimeModThree d r` by $d$ and $2d$ are disjoint. -/
theorem disjoint_coprimeModThree_shift_one_two (d r : ℕ) :
    Disjoint ((coprimeModThree d r).image (· + d)) ((coprimeModThree d r).image (· + 2 * d)) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rcases Finset.mem_image.mp hx1 with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
  have := (mem_coprimeModThree.mp ha₁).2.1; omega

/-- **Ternary shift partition for $9 \mid m$**: when $m > 0$ and $9 \mid m$,
`Nat.coprimeModThree m r` is the union of `Nat.coprimeModThree (m / 3) r` and its translates by
$m / 3$ and $2(m / 3)$. -/
theorem coprimeModThree_eq_union_shift_of_nine_dvd {m : ℕ} (hm0 : 0 < m) (hm9 : 9 ∣ m) (r : ℕ) :
    coprimeModThree m r =
      coprimeModThree (m / 3) r ∪ (coprimeModThree (m / 3) r).image (· + m / 3) ∪
        (coprimeModThree (m / 3) r).image (· + 2 * (m / 3)) := by
  obtain ⟨t, rfl⟩ := hm9
  have ht0 : 0 < t := by omega
  set d := 3 * t
  rw [show 9 * t / 3 = d by omega]
  ext k; simp only [Finset.mem_union, Finset.mem_image, mem_coprimeModThree]
  refine ⟨?_, ?_⟩
  · rintro ⟨hk1, hkm, hkcop, hkmod⟩
    have hcop_d : k.Coprime d := (coprime_add_mul_iff_of_nine_dvd k 0).mp (by simpa using hkcop)
    have hndvd_d : ¬ d ∣ k := fun hdvd ↦ by
      have hd1 : d ∣ Nat.gcd k d := Nat.dvd_gcd hdvd (dvd_refl d)
      rw [hcop_d] at hd1
      have hd_le : d ≤ 1 := Nat.le_of_dvd (by decide) hd1
      dsimp [d] at hd_le; omega
    have hr_pos : 1 ≤ k % d := by have := Nat.dvd_iff_mod_eq_zero.not.mp hndvd_d; omega
    have hr_lt : k % d < d := Nat.mod_lt k (by omega)
    have hq_lt : k / d < 3 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hr_cop : (k % d).Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
        ← Nat.coprime_iff_gcd_eq_one] at hcop_d
      exact hcop_d
    have hdiv := Nat.div_add_mod k d
    have hr_mod : (k % d) % 3 = r := by
      have h1 : (d * (k / d) + k % d) % 3 = r := hdiv.symm ▸ hkmod
      rw [mul_comm d, ← add_comm (k % d), add_mul_mod_three_of_three_mul] at h1; exact h1
    interval_cases hq : k / d
    · rw [mul_zero, zero_add] at hdiv
      exact Or.inl (Or.inl ⟨by omega, by omega, hdiv ▸ hr_cop, by omega⟩)
    · exact Or.inl (Or.inr ⟨k % d, ⟨hr_pos, hr_lt, hr_cop, hr_mod⟩, by omega⟩)
    · exact Or.inr ⟨k % d, ⟨hr_pos, hr_lt, hr_cop, hr_mod⟩, by omega⟩
  · rintro ((⟨ha1, ha_lt, ha_cop, ha_mod⟩ | ⟨a, ⟨ha1, ha_lt, ha_cop, ha_mod⟩, hk_eq⟩) |
      ⟨a, ⟨ha1, ha_lt, ha_cop, ha_mod⟩, hk_eq⟩)
    · exact ⟨ha1, by omega, by simpa using (coprime_add_mul_iff_of_nine_dvd k 0).mpr ha_cop, ha_mod⟩
    · subst hk_eq
      exact ⟨by omega, by omega,
        by simpa only [one_mul] using (coprime_add_mul_iff_of_nine_dvd a 1).mpr ha_cop,
        by dsimp only [d]; simpa only [one_mul] using
          (add_mul_mod_three_of_three_mul t a 1).trans ha_mod⟩
    · subst hk_eq
      exact ⟨by omega, by omega, (coprime_add_mul_iff_of_nine_dvd a 2).mpr ha_cop,
        (add_mul_mod_three_of_three_mul t a 2).trans ha_mod⟩

/-- For $m > 0$ with $9 \mid m$, summing $f : \mathbb{N} \to M$ over `Nat.coprimeModThree m r`
splits into three shifted sums over `Nat.coprimeModThree (m / 3) r`. -/
theorem sum_coprimeModThree_of_nine_dvd {M : Type*} [AddCommMonoid M] {m : ℕ} (hm0 : 0 < m)
    (hm9 : 9 ∣ m) (r : ℕ) (f : ℕ → M) :
    ∑ k ∈ coprimeModThree m r, f k =
      ∑ k ∈ coprimeModThree (m / 3) r, f k +
        ∑ k ∈ coprimeModThree (m / 3) r, f (k + m / 3) +
        ∑ k ∈ coprimeModThree (m / 3) r, f (k + 2 * (m / 3)) := by
  have hd012 : Disjoint
      (coprimeModThree (m / 3) r ∪ (coprimeModThree (m / 3) r).image (· + m / 3))
      ((coprimeModThree (m / 3) r).image (· + 2 * (m / 3))) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_coprimeModThree_shift_two (m / 3) r,
        disjoint_coprimeModThree_shift_one_two (m / 3) r⟩
  rw [coprimeModThree_eq_union_shift_of_nine_dvd hm0 hm9 r, Finset.sum_union hd012,
    Finset.sum_union (disjoint_coprimeModThree_shift_one (m / 3) r),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- For $m > 0$ with $9 \mid m$,
`#(Nat.coprimeModThree m r) = 3 * #(Nat.coprimeModThree (m / 3) r)`. -/
theorem card_coprimeModThree_of_nine_dvd {m : ℕ} (hm0 : 0 < m) (hm9 : 9 ∣ m) (r : ℕ) :
    #(coprimeModThree m r) = 3 * #(coprimeModThree (m / 3) r) := by
  have h := sum_coprimeModThree_of_nine_dvd hm0 hm9 r (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; omega

end CoprimeModThree

end Nat

namespace ZMod

section UnitModThreeSubgroup

/-- The subgroup of units in $(\mathbb{Z}/m\mathbb{Z})^\times$ congruent to $1 \pmod 3$, defined as
the kernel of `ZMod.unitsMap hm` for $3 \mid m$. -/
def unitModThreeSubgroup (m : ℕ) (hm : 3 ∣ m) : Subgroup (ZMod m)ˣ :=
  (ZMod.unitsMap hm).ker

/-- Definitional unfolding of `ZMod.unitModThreeSubgroup`. -/
theorem unitModThreeSubgroup_def (m : ℕ) (hm : 3 ∣ m) :
    unitModThreeSubgroup m hm = (ZMod.unitsMap hm).ker := rfl

/-- Membership characterization for `ZMod.unitModThreeSubgroup`. -/
@[simp, grind =]
theorem mem_unitModThreeSubgroup {m : ℕ} (hm : 3 ∣ m) {u : (ZMod m)ˣ} :
    u ∈ unitModThreeSubgroup m hm ↔ ZMod.unitsMap hm u = 1 := Iff.rfl

/-- For $m > 0$ with $3 \mid m$, $u \in (\mathbb{Z}/m\mathbb{Z})^\times$ lies in
`ZMod.unitModThreeSubgroup m hm` iff $\widetilde{u} \equiv 1 \pmod 3$. -/
theorem mem_unitModThreeSubgroup_iff_val_mod_three {m : ℕ} (hm0 : 0 < m) (hm : 3 ∣ m)
    {u : (ZMod m)ˣ} :
    u ∈ unitModThreeSubgroup m hm ↔ (u : ZMod m).val % 3 = 1 := by
  have : NeZero m := ⟨hm0.ne'⟩
  rw [mem_unitModThreeSubgroup, Units.ext_iff, Units.val_one, ZMod.unitsMap_val]
  have hcast : ((u : ZMod m).cast : ZMod 3) = (((u : ZMod m).val : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_val (u : ZMod m)]
  rw [hcast, show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl, ZMod.natCast_eq_natCast_iff]
  simp [Nat.ModEq]

private lemma unitsMap_three_surjective {m : ℕ} (hm : 3 ∣ m) :
    Function.Surjective (ZMod.unitsMap hm) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · intro y
    have hy : y = 1 ∨ y = -1 := by
      have h12 : (y : ZMod 3) = 1 ∨ (y : ZMod 3) = 2 := by
        have hne : (y : ZMod 3) ≠ 0 := y.isUnit.ne_zero
        have hlt : (y : ZMod 3).val < 3 := ZMod.val_lt _
        have h0 : (y : ZMod 3).val ≠ 0 := fun h ↦
          hne (by rw [← ZMod.natCast_zmod_val (y : ZMod 3), h]; rfl)
        interval_cases hval : (y : ZMod 3).val
        · contradiction
        · left; rw [← ZMod.natCast_zmod_val (y : ZMod 3), hval]; rfl
        · right; rw [← ZMod.natCast_zmod_val (y : ZMod 3), hval]; rfl
      rcases h12 with h1 | h2
      · left; exact Units.ext h1
      · right; exact Units.ext (by rw [Units.val_neg, Units.val_one, h2]; decide)
    rcases hy with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, Units.ext (by simp [ZMod.unitsMap_val])⟩
  · have : NeZero m := ⟨hm0.ne'⟩; exact ZMod.unitsMap_surjective hm

/-- For any $m$ with $3 \mid m$, `ZMod.unitModThreeSubgroup m hm` has index $2$ in
$(\mathbb{Z}/m\mathbb{Z})^\times$. -/
theorem index_unitModThreeSubgroup {m : ℕ} (hm : 3 ∣ m) :
    (unitModThreeSubgroup m hm).index = 2 := by
  rw [unitModThreeSubgroup_def, Subgroup.index_ker,
    (ZMod.unitsMap hm).range_eq_top_of_surjective (unitsMap_three_surjective hm),
    Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime Nat.prime_three]

/-- For $m > 0$ with $3 \mid m$, `ZMod.unitModThreeSubgroup m hm` has cardinality $\varphi(m)/2$. -/
theorem natCard_unitModThreeSubgroup {m : ℕ} (hm0 : 0 < m) (hm : 3 ∣ m) :
    Nat.card (unitModThreeSubgroup m hm) = m.totient / 2 := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hmul := (unitModThreeSubgroup m hm).index_mul_card
  rw [index_unitModThreeSubgroup hm, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
    ZMod.card_units_eq_totient] at hmul
  omega

end UnitModThreeSubgroup

end ZMod

namespace IsCyclotomicExtension

section CyclotomicIrreducibility

private lemma isCyclotomicExtension_rat_congr {S : Set ℕ} {E : Type*} [Field E]
    {a₁ : Algebra ℚ E} (a₂ : Algebra ℚ E) (h : @IsCyclotomicExtension S ℚ E _ _ a₁) :
    @IsCyclotomicExtension S ℚ E _ _ a₂ := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _; exact h

private lemma isScalarTower_rat_of_field {E K : Type*} [Field E] [Algebra ℚ E] [Field K]
    [Algebra E K] [Algebra ℚ K] : IsScalarTower ℚ E K :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    rw [eq_ratCast (algebraMap ℚ K) q, eq_ratCast (algebraMap ℚ E) q, map_ratCast]

/-- Any level-$3$ cyclotomic extension $E/\mathbb{Q}$ has degree $[E : \mathbb{Q}] = 2$. -/
theorem finrank_eisenstein {E : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] : Module.finrank ℚ E = 2 := by
  rw [IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3)),
    Nat.totient_prime Nat.prime_three]

private lemma isScalarTower_rat_intermediateField {K : Type*} [Field K] [a : Algebra ℚ K]
    (L : IntermediateField ℚ K) : IsScalarTower ℚ L K := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact L.toSubalgebra.isScalarTower_mid

private lemma adjoin_pow_three_eq_top {K : Type*} [Field K] [Algebra ℚ K] {m : ℕ}
    (hcop : Nat.Coprime 3 m) {η : K} (hη : IsPrimitiveRoot η (3 * m)) (h3m_pos : 0 < 3 * m)
    [IsCyclotomicExtension {3 * m} ℚ K] :
    (IntermediateField.adjoin (IntermediateField.adjoin ℚ {η ^ m}) {η ^ 3} :
      IntermediateField (IntermediateField.adjoin ℚ {η ^ m}) K) = ⊤ := by
  have : NeZero (3 * m) := ⟨h3m_pos.ne'⟩
  let E' : IntermediateField ℚ K := IntermediateField.adjoin ℚ {η ^ m}
  have : IsScalarTower ℚ E' K := isScalarTower_rat_intermediateField E'
  have hη_mem : η ∈ IntermediateField.adjoin E' {η ^ 3} := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hη_ne : η ≠ 0 := hη.ne_zero h3m_pos.ne'
    let ωE : E' := ⟨η ^ m, IntermediateField.mem_adjoin_simple_self ℚ (η ^ m)⟩
    have hpow_eq : (η ^ 3) ^ u * (algebraMap E' K ωE) ^ v = η := by
      change (η ^ 3) ^ u * (η ^ m) ^ v = η
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hη_ne]
      have hexp : ((3 : ℕ) : ℤ) * u + (m : ℤ) * v = 1 := by linear_combination huv
      rw [hexp, zpow_one]
    have h1 : (η ^ 3) ^ u ∈ IntermediateField.adjoin E' {η ^ 3} :=
      zpow_mem (IntermediateField.mem_adjoin_simple_self E' (η ^ 3)) u
    have h2 : (algebraMap E' K ωE) ^ v ∈ IntermediateField.adjoin E' {η ^ 3} :=
      zpow_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin E' {η ^ 3}) ωE) v
    have hmem := mul_mem h1 h2
    rwa [hpow_eq] at hmem
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_top, eq_top_iff]
  have hK_top : IntermediateField.adjoin ℚ {η} = (⊤ : IntermediateField ℚ K) := by
    rw [hη.adjoin_singleton_eq_adjoin_nth_roots, eq_top_iff]
    intro x _
    exact Algebra.adjoin_le (fun b hb ↦ IntermediateField.subset_adjoin ℚ _ hb)
      ((IsCyclotomicExtension.iff_singleton (3 * m) ℚ K).mp inferInstance |>.2 x)
  rwa [← hK_top, IntermediateField.adjoin_simple_le_iff]

private lemma irreducible_cyclotomic_of_not_three_dvd_aux {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra ℚ K] {m : ℕ} (hm : ¬ 3 ∣ m)
    (hm0 : 0 < m) [IsCyclotomicExtension {3 * m} ℚ K] :
    Irreducible (Polynomial.cyclotomic m E) := by
  have hcop : Nat.Coprime 3 m := Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr hm
  have h3m_pos : 0 < 3 * m := by positivity
  have : NeZero (3 * m) := ⟨h3m_pos.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  let η : K := IsCyclotomicExtension.zeta (3 * m) ℚ K
  have hη : IsPrimitiveRoot η (3 * m) := IsCyclotomicExtension.zeta_spec (3 * m) ℚ K
  have hω : IsPrimitiveRoot (η ^ m) 3 := hη.pow h3m_pos (mul_comm 3 m)
  have hζ : IsPrimitiveRoot (η ^ 3) m := hη.pow h3m_pos rfl
  let E' : IntermediateField ℚ K := IntermediateField.adjoin ℚ {η ^ m}
  have hadj_top := adjoin_pow_three_eq_top hcop hη h3m_pos
  have hcyc_E' : @IsCyclotomicExtension {3} ℚ E' _ _ E'.algebra' :=
    hω.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsCyclotomicExtension {3} ℚ E' := isCyclotomicExtension_rat_congr inferInstance hcyc_E'
  have e : E ≃ₐ[ℚ] E' := IsCyclotomicExtension.algEquiv {3} ℚ E E'
  have hcyc_adj : IsCyclotomicExtension {m} E' (IntermediateField.adjoin E' {η ^ 3}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension E'
  have : IsCyclotomicExtension {m} E' K :=
    IsCyclotomicExtension.equiv {m} E' (IntermediateField.adjoin E' {η ^ 3})
      ((IntermediateField.equivOfEq hadj_top).trans IntermediateField.topEquiv)
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {3 * m} ℚ K
  have : FiniteDimensional ℚ E' := Module.Finite.left ℚ E' K
  have hmul := Module.finrank_mul_finrank ℚ E' K
  have hK_rank : Module.finrank ℚ K = 2 * m.totient := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat h3m_pos),
      Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
  have hE'_rank : Module.finrank ℚ E' = 2 := by
    rw [IntermediateField.adjoin.finrank (hω.isIntegral (by decide)).tower_top,
      ← hω.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by decide)),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime Nat.prime_three]
  rw [hK_rank, hE'_rank] at hmul
  have hirr' : Irreducible (Polynomial.cyclotomic m E') :=
    (IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient E' K).mpr (by omega)
  have hmap : (Polynomial.cyclotomic m E').map e.symm.toRingHom = Polynomial.cyclotomic m E := by
    rw [Polynomial.map_cyclotomic]
  rw [← hmap, show (Polynomial.cyclotomic m E').map e.symm.toRingHom =
    Polynomial.mapEquiv e.symm.toRingEquiv (Polynomial.cyclotomic m E') from rfl,
    MulEquiv.irreducible_iff]
  exact hirr'

/-- Over any level-$3$ cyclotomic field $E/\mathbb{Q}$, $\Phi_m(X)$ is irreducible over $E$
whenever $3 \nmid m$. -/
theorem irreducible_cyclotomic_of_not_three_dvd {E : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] {m : ℕ} (hm : ¬ 3 ∣ m) :
    Irreducible (Polynomial.cyclotomic m E) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (h0 ▸ dvd_zero 3)
  have : NeZero (3 * m) := ⟨by positivity⟩
  have : IsCyclotomicExtension {3 * m} ℚ (CyclotomicField (3 * m) ℚ) :=
    CyclotomicField.isCyclotomicExtension (3 * m) ℚ
  exact irreducible_cyclotomic_of_not_three_dvd_aux (K := CyclotomicField (3 * m) ℚ) hm hm0

private lemma not_irreducible_cyclotomic_of_three_dvd_aux {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm : 3 ∣ m) (hm0 : 0 < m)
    [IsCyclotomicExtension {m} E K] : ¬ Irreducible (Polynomial.cyclotomic m E) := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hEchar : CharZero E := (RingHom.charZero_iff (algebraMap ℚ E).injective).mp inferInstance
  have : CharZero K := (RingHom.charZero_iff (algebraMap E K).injective).mp hEchar
  have : Algebra ℚ K := DivisionRing.toRatAlgebra
  have : IsScalarTower ℚ E K := isScalarTower_rat_of_field
  have htrans : IsCyclotomicExtension ({3} ∪ {m} : Set ℕ) ℚ K :=
    IsCyclotomicExtension.trans {3} {m} ℚ E K (algebraMap E K).injective
  have : IsCyclotomicExtension {m} ℚ K := by
    rw [Set.union_comm] at htrans
    exact (IsCyclotomicExtension.iff_union_of_dvd (S := {m}) (n := 3) (A := ℚ) (B := K)
      ⟨m, Set.mem_singleton m, hm0.ne', hm⟩).mpr htrans
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {3} ℚ E
  have hmul := Module.finrank_mul_finrank ℚ E K
  rw [finrank_eisenstein, IsCyclotomicExtension.finrank K
    (Polynomial.cyclotomic.irreducible_rat hm0)] at hmul
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm0
  rw [IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient E K]
  omega

/-- Over any level-$3$ cyclotomic field $E/\mathbb{Q}$, $\Phi_m(X)$ is reducible whenever
$3 \mid m$. -/
theorem not_irreducible_cyclotomic_of_three_dvd {E : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] {m : ℕ} (hm : 3 ∣ m) :
    ¬ Irreducible (Polynomial.cyclotomic m E) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have : NeZero m := ⟨hm0.ne'⟩
  have : CharZero E := (RingHom.charZero_iff (algebraMap ℚ E).injective).mp inferInstance
  have : IsCyclotomicExtension {m} E (CyclotomicField m E) :=
    CyclotomicField.isCyclotomicExtension m E
  exact not_irreducible_cyclotomic_of_three_dvd_aux (K := CyclotomicField m E) hm hm0

/-- Over any level-$3$ cyclotomic field $E/\mathbb{Q}$, $\Phi_m(X)$ is irreducible over $E$ if and
only if $3 \nmid m$. -/
theorem irreducible_cyclotomic_iff_not_three_dvd {E : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] (m : ℕ) :
    Irreducible (Polynomial.cyclotomic m E) ↔ ¬ 3 ∣ m :=
  ⟨fun h hdvd ↦ not_irreducible_cyclotomic_of_three_dvd hdvd h,
    irreducible_cyclotomic_of_not_three_dvd⟩

/-- If $3 \nmid m$ and $P \in E[X]$ vanishes at a primitive $m$-th root of unity $\zeta$ in an
$E$-field $K$, then $\Phi_m \mid P$ in $E[X]$. -/
theorem cyclotomic_dvd_of_aeval_eq_zero_of_not_three_dvd {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm : ¬ 3 ∣ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {P : E[X]} (hP : Polynomial.aeval ζ P = 0) :
    Polynomial.cyclotomic m E ∣ P := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (h0 ▸ dvd_zero 3)
  have hirr := irreducible_cyclotomic_of_not_three_dvd (E := E) hm
  have haeval : Polynomial.aeval ζ (Polynomial.cyclotomic m E) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact hζ.isRoot_cyclotomic hm0
  rw [← (minpoly.eq_of_irreducible_of_monic hirr haeval (Polynomial.cyclotomic.monic m E)).symm]
  exact minpoly.dvd E ζ hP

/-- If $3 \nmid m$ and $P \in E[X]$ vanishes at a primitive $m$-th root $\zeta \in K$, then $P$
vanishes at $\zeta^k$ for every $k$ coprime to $m$. -/
theorem aeval_pow_eq_zero_of_not_three_dvd {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm : ¬ 3 ∣ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {P : E[X]} (hP : Polynomial.aeval ζ P = 0) (k : ℕ)
    (hk : k.Coprime m) : Polynomial.aeval (ζ ^ k) P = 0 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (h0 ▸ dvd_zero 3)
  obtain ⟨Q, rfl⟩ := cyclotomic_dvd_of_aeval_eq_zero_of_not_three_dvd hm hζ hP
  have haeval : Polynomial.aeval (ζ ^ k) (Polynomial.cyclotomic m E) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact (hζ.pow_of_coprime k hk).isRoot_cyclotomic hm0
  rw [map_mul, haeval, zero_mul]

/-- If $3 \nmid m$ and $P \in E[X]$ vanishes at a primitive $m$-th root $\zeta \in K$, then $P$
vanishes at $\zeta^{-1}$. -/
theorem aeval_inv_eq_zero_of_not_three_dvd {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm : ¬ 3 ∣ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {P : E[X]} (hP : Polynomial.aeval ζ P = 0) :
    Polynomial.aeval ζ⁻¹ P = 0 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (h0 ▸ dvd_zero 3)
  obtain ⟨Q, rfl⟩ := cyclotomic_dvd_of_aeval_eq_zero_of_not_three_dvd hm hζ hP
  have haeval : Polynomial.aeval ζ⁻¹ (Polynomial.cyclotomic m E) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact hζ.inv.isRoot_cyclotomic hm0
  rw [map_mul, haeval, zero_mul]

end CyclotomicIrreducibility

end IsCyclotomicExtension

namespace Polynomial

section HalfCyclotomicModThree

/-- The mod-$3$ half-cyclotomic polynomial $\Phi_{m,3}^r(\zeta; X) = \prod_{a \in
\mathrm{coprimeModThree}(m, r)} (X - \zeta^a)$ over a commutative ring $K$. -/
noncomputable def halfCyclotomicModThree {K : Type*} [CommRing K] (ζ : K) (m r : ℕ) : K[X] :=
  ∏ a ∈ Nat.coprimeModThree m r, (X - C (ζ ^ a))

/-- Definitional unfolding of `Polynomial.halfCyclotomicModThree`. -/
theorem halfCyclotomicModThree_def {K : Type*} [CommRing K] (ζ : K) (m r : ℕ) :
    halfCyclotomicModThree ζ m r = ∏ a ∈ Nat.coprimeModThree m r, (X - C (ζ ^ a)) := rfl

/-- `Polynomial.halfCyclotomicModThree ζ m r` is monic. -/
theorem monic_halfCyclotomicModThree {K : Type*} [CommRing K] (ζ : K) (m r : ℕ) :
    (halfCyclotomicModThree ζ m r).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- `Polynomial.halfCyclotomicModThree ζ m r` has `natDegree` equal to
`#(Nat.coprimeModThree m r)`. -/
@[simp, grind =]
theorem natDegree_halfCyclotomicModThree {K : Type*} [CommRing K] [Nontrivial K]
    (ζ : K) (m r : ℕ) :
    (halfCyclotomicModThree ζ m r).natDegree = #(Nat.coprimeModThree m r) := by
  rw [halfCyclotomicModThree_def, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
    Finset.sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _]
  simp

/-- Ring homomorphisms commute with `Polynomial.halfCyclotomicModThree`. -/
theorem map_halfCyclotomicModThree {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (ζ : K) (m r : ℕ) :
    (halfCyclotomicModThree ζ m r).map f = halfCyclotomicModThree (f ζ) m r := by
  simp [halfCyclotomicModThree_def, Polynomial.map_prod]

/-- Over an integral domain $K$, for $m > 0$ with $3 \mid m$ and a primitive $m$-th root of unity
$\zeta \in K$, $\Phi_{m,3}^1(\zeta; X)\,\Phi_{m,3}^2(\zeta; X) = \Phi_m(X)$. -/
theorem halfCyclotomicModThree_mul_halfCyclotomicModThree {K : Type*} [CommRing K] [IsDomain K]
    {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    halfCyclotomicModThree ζ m 1 * halfCyclotomicModThree ζ m 2 = cyclotomic m K := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hm1 : 1 < m := (Nat.le_of_dvd hm0 hm3).trans_lt' (by decide)
  rw [halfCyclotomicModThree_def, halfCyclotomicModThree_def,
    ← Finset.prod_union (Nat.coprimeModThree_disjoint m),
    Nat.coprimeModThree_union_of_three_dvd hm3, cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
  refine Finset.prod_bij (fun a _ ↦ ζ ^ a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at ha; rw [mem_primitiveRoots hm0]; exact hζ.pow_of_coprime a ha.2
  · rw [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂; exact hζ.pow_inj ha₁.1.2 ha₂.1.2 heq
  · rw [mem_primitiveRoots hm0] at hμ
    obtain ⟨k, hk_lt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    have hk_cop : k.Coprime m := (hζ.pow_iff_coprime hm0 k).mp hμ
    have hk0 : k ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hk_cop; omega
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk0, hk_lt⟩,
      hk_cop⟩, rfl⟩

private lemma mul_mod_mem_coprimeModThree {m r s t c a : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    (hc : c.Coprime m) (hcmod : c % 3 = s) (ha : a ∈ Nat.coprimeModThree m r)
    (hrs : (s * r) % 3 = t) :
    (c * a) % m ∈ Nat.coprimeModThree m t := by
  rcases Nat.mem_coprimeModThree.mp ha with ⟨_, _, ha_cop, ha_mod⟩
  have hm1 : 1 < m := (Nat.le_of_dvd hm0 hm3).trans_lt' (by decide)
  have hcop : ((c * a) % m).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.Coprime.gcd_eq_one (Nat.Coprime.mul_left hc ha_cop)
  have hpos : 1 ≤ (c * a) % m := by
    by_contra h0
    have hz : (c * a) % m = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hcop; omega
  have hmod3 : ((c * a) % m) % 3 = t := by
    obtain ⟨q, hq⟩ := hm3
    have hdiv : 3 * (q * (c * a / m)) + (c * a) % m = c * a := by
      rw [← mul_assoc, ← hq]; exact Nat.div_add_mod (c * a) m
    have h1 : (c * a) % 3 = ((c * a) % m) % 3 := by
      conv_lhs => rw [← hdiv, Nat.mul_add_mod]
    rw [← h1, Nat.mul_mod, hcmod, ha_mod, hrs]
  exact Nat.mem_coprimeModThree.mpr ⟨hpos, Nat.mod_lt _ hm0, hcop, hmod3⟩

/-- Galois invariance of `Polynomial.halfCyclotomicModThree ζ m r` under $\zeta \mapsto \zeta^c$
when $c$ is coprime to $m$ and $c \equiv 1 \pmod 3$. -/
theorem halfCyclotomicModThree_pow_of_mod_three_eq_one {K : Type*} [CommRing K] {m c : ℕ}
    (hm0 : 0 < m) (hm3 : 3 ∣ m) {ζ : K} (hζ : ζ ^ m = 1) (hc : c.Coprime m) (hc1 : c % 3 = 1)
    (r : ℕ) :
    halfCyclotomicModThree (ζ ^ c) m r = halfCyclotomicModThree ζ m r := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hm1 : 1 < m := (Nat.le_of_dvd hm0 hm3).trans_lt' (by decide)
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime c hc
  let d : ℕ := (u⁻¹ : (ZMod m)ˣ).val.val
  have hd_cop : d.Coprime m := ZMod.val_coe_unit_coprime (u⁻¹)
  have hd_mod : d % 3 = 1 := by
    have h1 : (c * d) % m = 1 := by
      have hu : (c : ZMod m) * (d : ZMod m) = 1 := by
        have huc : (u : ZMod m) = (c : ZMod m) := by simp [u]
        have hud : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (d : ZMod m) := by simp [d]
        rw [← huc, ← hud, Units.mul_inv]
      have hval := congrArg ZMod.val hu
      rwa [← Nat.cast_one (R := ZMod m), ZMod.val_natCast_of_lt hm1, ← Nat.cast_mul,
        ZMod.val_natCast] at hval
    obtain ⟨q, hq⟩ := hm3
    have hdiv : 3 * (q * (c * d / m)) + (c * d) % m = c * d := by
      rw [← mul_assoc, ← hq]; exact Nat.div_add_mod (c * d) m
    have hcd3 : (c * d) % 3 = 1 := by conv_lhs => rw [← hdiv, Nat.mul_add_mod, h1]
    rw [Nat.mul_mod, hc1, one_mul, Nat.mod_mod] at hcd3; exact hcd3
  rw [halfCyclotomicModThree_def, halfCyclotomicModThree_def]
  refine Finset.prod_bij (fun a _ ↦ (c * a) % m) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    (fun b hb ↦ ?_) (fun a _ ↦ by rw [← pow_mul, pow_mod_eq_pow_of_pow_eq_one hζ])
  · by_cases hr : r < 3
    · exact mul_mod_mem_coprimeModThree hm0 hm3 hc hc1 ha (by rw [one_mul, Nat.mod_eq_of_lt hr])
    · have := (Nat.mem_coprimeModThree.mp ha).2.2.2; omega
  · have hmod : ((c : ZMod m) * (a₁ : ZMod m)) = (c : ZMod m) * (a₂ : ZMod m) := by
      have := congrArg (Nat.cast (R := ZMod m)) heq; simpa [ZMod.natCast_mod] using this
    have hval := congrArg ZMod.val (((ZMod.isUnit_iff_coprime c m).mpr hc).mul_left_cancel hmod)
    rwa [ZMod.val_natCast_of_lt (Nat.mem_coprimeModThree.mp ha₁).2.1,
      ZMod.val_natCast_of_lt (Nat.mem_coprimeModThree.mp ha₂).2.1] at hval
  · refine ⟨(d * b) % m, ?_, ?_⟩
    · by_cases hr : r < 3
      · exact mul_mod_mem_coprimeModThree hm0 hm3 hd_cop hd_mod hb
          (by rw [one_mul, Nat.mod_eq_of_lt hr])
      · have := (Nat.mem_coprimeModThree.mp hb).2.2.2; omega
    · have hcd : (c : ZMod m) * ((d * b) % m : ℕ) = (b : ZMod m) := by
        have huc : (u : ZMod m) = (c : ZMod m) := by simp [u]
        have hud : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (d : ZMod m) := by simp [d]
        simp only [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ← huc, ← hud, Units.mul_inv,
          one_mul]
      have hval := congrArg ZMod.val hcd
      rwa [← Nat.cast_mul, ZMod.val_natCast,
        ZMod.val_natCast_of_lt (Nat.mem_coprimeModThree.mp hb).2.1] at hval

end HalfCyclotomicModThree

end Polynomial

namespace IsCyclotomicExtension

section EisensteinSubfield

/-- The Eisenstein quadratic subfield $L = \mathbb{Q}(\zeta^{m/3}) \subseteq K$ inside a
level-$m$ cyclotomic field $K/\mathbb{Q}$ ($3 \mid m$). -/
noncomputable def eisensteinSubfield (m : ℕ) (K : Type*) [Field K] [Algebra ℚ K] (ζ : K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {ζ ^ (m / 3)}

/-- Definitional unfolding of `IsCyclotomicExtension.eisensteinSubfield`. -/
theorem eisensteinSubfield_def (m : ℕ) (K : Type*) [Field K] [Algebra ℚ K] (ζ : K) :
    eisensteinSubfield m K ζ = IntermediateField.adjoin ℚ {ζ ^ (m / 3)} := rfl

/-- When $m > 0$, $3 \mid m$, and $\zeta \in K$ is a primitive $m$-th root of unity,
$\zeta^{m/3}$ is a primitive $3$-rd root of unity. -/
theorem isPrimitiveRoot_pow_div_three {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*} [CommRing K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    IsPrimitiveRoot (ζ ^ (m / 3)) 3 := by
  obtain ⟨d, rfl⟩ := hm3
  rw [Nat.mul_div_cancel_left d (by decide : 0 < 3)]
  exact hζ.pow hm0 (mul_comm 3 d)

/-- `IsCyclotomicExtension.eisensteinSubfield m K ζ` equals the intermediate field generated by
all $3$-rd roots of unity in $K$. -/
theorem eisensteinSubfield_eq_adjoin_roots {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    eisensteinSubfield m K ζ = IntermediateField.adjoin ℚ {b : K | b ^ 3 = 1} := by
  rw [eisensteinSubfield_def]
  exact (isPrimitiveRoot_pow_div_three hm0 hm3 hζ).adjoin_singleton_eq_adjoin_nth_roots

/-- `IsCyclotomicExtension.eisensteinSubfield m K ζ` is a level-$3$ cyclotomic extension of
$\mathbb{Q}$. -/
theorem isCyclotomicExtension_eisensteinSubfield {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    IsCyclotomicExtension {3} ℚ (eisensteinSubfield m K ζ) := by
  rw [eisensteinSubfield_def]
  exact isCyclotomicExtension_rat_congr inferInstance
    ((isPrimitiveRoot_pow_div_three hm0 hm3 hζ).intermediateField_adjoin_isCyclotomicExtension ℚ)

/-- When $m > 0$ and $3 \mid m$, `[L : ℚ] = 2` for $L = \mathrm{eisensteinSubfield}\,m\,K\,\zeta$.
-/
theorem finrank_eisensteinSubfield {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*} [Field K]
    [Algebra ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    Module.finrank ℚ (eisensteinSubfield m K ζ) = 2 := by
  have hω := isPrimitiveRoot_pow_div_three hm0 hm3 hζ
  have hint : IsIntegral ℚ (ζ ^ (m / 3)) := (hω.isIntegral (by decide)).tower_top
  rw [eisensteinSubfield_def, IntermediateField.adjoin.finrank hint,
    ← hω.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by decide)),
    Polynomial.natDegree_cyclotomic, Nat.totient_prime Nat.prime_three]

/-- In a level-$m$ cyclotomic field $K/\mathbb{Q}$ ($m > 0$, $3 \mid m$), $[K : L] = \varphi(m)/2$.
-/
theorem finrank_eisensteinSubfield_top {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*} [Field K]
    [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    Module.finrank (eisensteinSubfield m K ζ) K = m.totient / 2 := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have hmul := Module.finrank_mul_finrank ℚ (eisensteinSubfield m K ζ) K
  have htot : Module.finrank ℚ K = m.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hm0)
  rw [finrank_eisensteinSubfield hm0 hm3 hζ, htot] at hmul; omega

/-- **Galois stabilizer of the Eisenstein subfield**: for $m > 0$ with $3 \mid m$,
$\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ fixes `eisensteinSubfield m K ζ` pointwise iff its
cyclotomic character lies in `ZMod.unitModThreeSubgroup m hm3`. -/
theorem mem_fixingSubgroup_eisensteinSubfield_iff {m : ℕ} [NeZero m] (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (σ : Gal(K/ℚ)) :
    σ ∈ (eisensteinSubfield m K ζ).fixingSubgroup ↔
      autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ ∈
        ZMod.unitModThreeSubgroup m hm3 := by
  have hm0 : 0 < m := NeZero.pos m
  let ω := ζ ^ (m / 3)
  have hω : IsPrimitiveRoot ω 3 := isPrimitiveRoot_pow_div_three hm0 hm3 hζ
  have hω_pow : ω ^ m = 1 := by
    obtain ⟨d, hd⟩ := hm3; rw [hd, pow_mul, hω.pow_eq_one, one_pow]
  rw [eisensteinSubfield_def, IntermediateField.mem_fixingSubgroup_iff]
  have hadj : (∀ x ∈ IntermediateField.adjoin ℚ {ω}, σ x = x) ↔ σ ω = ω := by
    simp only [← AlgEquiv.smul_def, IntermediateField.forall_mem_adjoin_smul_eq_self_iff,
      Set.mem_singleton_iff, forall_eq]
  rw [hadj]
  set u : (ZMod m)ˣ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat hm0) σ
  have hσω : σ ω = ω ^ (u : ZMod m).val :=
    autEquivPow_apply_of_pow_eq_one K (Polynomial.cyclotomic.irreducible_rat hm0) σ hω_pow
  rw [hσω, ZMod.mem_unitModThreeSubgroup_iff_val_mod_three hm0 hm3]
  have hmod := pow_mod_eq_pow_of_pow_eq_one hω.pow_eq_one (u : ZMod m).val
  rw [← hmod]; nth_rw 2 [← pow_one ω]
  exact ⟨fun h ↦ hω.pow_inj (Nat.mod_lt _ (by decide)) (by decide) h, fun h ↦ by rw [h]⟩

/-- **Group isomorphism $\mathrm{Gal}(K/L) \simeq^* \mathrm{unitModThreeSubgroup}(m)$**. -/
noncomputable def eisensteinSubfieldGalEquiv {m : ℕ} [NeZero m] (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    Gal(K/eisensteinSubfield m K ζ) ≃* ZMod.unitModThreeSubgroup m hm3 :=
  let χ := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  (eisensteinSubfield m K ζ).fixingSubgroupEquiv.symm.trans <|
    (χ.subgroupMap (eisensteinSubfield m K ζ).fixingSubgroup).trans <|
      MulEquiv.subgroupCongr <| by
        ext u
        simp only [χ, Subgroup.mem_map, mem_fixingSubgroup_eisensteinSubfield_iff hm3 hζ]
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
          fun hu ↦ ⟨χ.symm u, by simpa [χ] using hu, χ.apply_symm_apply u⟩⟩

/-- Underlying $(\mathbb{Z}/m\mathbb{Z})^\times$-exponent of an element of $\mathrm{Gal}(K/L)$
under `IsCyclotomicExtension.eisensteinSubfieldGalEquiv`. -/
@[simp, grind =]
theorem coe_eisensteinSubfieldGalEquiv_apply {m : ℕ} [NeZero m] (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (τ : Gal(K/eisensteinSubfield m K ζ)) :
    (eisensteinSubfieldGalEquiv hm3 hζ τ : (ZMod m)ˣ) =
      autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
        ((eisensteinSubfield m K ζ).fixingSubgroupEquiv.symm τ).val := rfl

end EisensteinSubfield

end IsCyclotomicExtension

namespace Polynomial

section ModThreeDescent

/-- The Galois-descended mod-$3$ half-cyclotomic polynomial $\Phi_{m,3}^r(X) \in L[X]$ over
$L = \mathrm{eisensteinSubfield}\,m\,K\,\zeta$. -/
noncomputable def halfCyclotomicModThreeLift (m : ℕ) {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) (r : ℕ) : (IsCyclotomicExtension.eisensteinSubfield m K ζ)[X] :=
  (IsCyclotomicExtension.eisensteinSubfield m K ζ).liftPoly (halfCyclotomicModThree ζ m r)

/-- Definitional unfolding of `Polynomial.halfCyclotomicModThreeLift`. -/
theorem halfCyclotomicModThreeLift_def (m : ℕ) {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : K) (r : ℕ) :
    halfCyclotomicModThreeLift m ζ r =
      (IsCyclotomicExtension.eisensteinSubfield m K ζ).liftPoly
        (halfCyclotomicModThree ζ m r) := rfl

/-- **Galois descent of $\Phi_{m,3}^r$**: every coefficient of `Polynomial.halfCyclotomicModThree
ζ m r` belongs to `IsCyclotomicExtension.eisensteinSubfield m K ζ`. -/
theorem coeff_halfCyclotomicModThree_mem_eisensteinSubfield {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (r i : ℕ) :
    (halfCyclotomicModThree ζ m r).coeff i ∈ IsCyclotomicExtension.eisensteinSubfield m K ζ := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  rw [← IsGalois.fixedField_fixingSubgroup (IsCyclotomicExtension.eisensteinSubfield m K ζ),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hu := (IsCyclotomicExtension.mem_fixingSubgroup_eisensteinSubfield_iff hm3 hζ σ).mp hσ
  have hc1 : ((IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat hm0) σ : (ZMod m)ˣ) : ZMod m).val % 3 = 1 :=
    (ZMod.mem_unitModThreeSubgroup_iff_val_mod_three hm0 hm3).mp hu
  have hc_cop : ((IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat hm0) σ : (ZMod m)ˣ) : ZMod m).val.Coprime m :=
    ZMod.val_coe_unit_coprime _
  have hmap : (halfCyclotomicModThree ζ m r).map σ.toRingHom =
      halfCyclotomicModThree ζ m r := by
    rw [map_halfCyclotomicModThree]
    change halfCyclotomicModThree (σ ζ) m r = halfCyclotomicModThree ζ m r
    rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K
      (Polynomial.cyclotomic.irreducible_rat hm0) σ hζ.pow_eq_one]
    exact halfCyclotomicModThree_pow_of_mod_three_eq_one hm0 hm3 hζ.pow_eq_one hc_cop hc1 r
  have hcoeff := congrArg (fun P : K[X] ↦ P.coeff i) hmap
  rwa [coeff_map] at hcoeff

/-- Mapping `Polynomial.halfCyclotomicModThreeLift m ζ r` along $L \hookrightarrow K$ recovers
`Polynomial.halfCyclotomicModThree ζ m r`. -/
@[simp, grind =]
theorem map_algebraMap_halfCyclotomicModThreeLift {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (r : ℕ) :
    (halfCyclotomicModThreeLift m ζ r).map
        (algebraMap (IsCyclotomicExtension.eisensteinSubfield m K ζ) K) =
      halfCyclotomicModThree ζ m r := by
  rw [halfCyclotomicModThreeLift_def]
  exact (IsCyclotomicExtension.eisensteinSubfield m K ζ).map_liftPoly_of_forall_coeff_mem
    (coeff_halfCyclotomicModThree_mem_eisensteinSubfield hm0 hm3 hζ r)

/-- `Polynomial.halfCyclotomicModThreeLift m ζ r` is monic. -/
theorem monic_halfCyclotomicModThreeLift {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (r : ℕ) :
    (halfCyclotomicModThreeLift m ζ r).Monic :=
  (monic_map_iff (f := algebraMap (IsCyclotomicExtension.eisensteinSubfield m K ζ) K)).mp <|
    (map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ r).symm ▸
      monic_halfCyclotomicModThree ζ m r

/-- `Polynomial.halfCyclotomicModThreeLift m ζ r` has `natDegree` equal to
`#(Nat.coprimeModThree m r)`. -/
@[simp, grind =]
theorem natDegree_halfCyclotomicModThreeLift {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (r : ℕ) :
    (halfCyclotomicModThreeLift m ζ r).natDegree = #(Nat.coprimeModThree m r) := by
  rw [← (monic_halfCyclotomicModThreeLift hm0 hm3 hζ r).natDegree_map
      (algebraMap (IsCyclotomicExtension.eisensteinSubfield m K ζ) K),
    map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ r, natDegree_halfCyclotomicModThree]

/-- `Polynomial.halfCyclotomicModThreeLift m ζ 1` has `natDegree` equal to $\varphi(m)/2$. -/
theorem natDegree_halfCyclotomicModThreeLift_one {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    (halfCyclotomicModThreeLift m ζ 1).natDegree = m.totient / 2 := by
  rw [natDegree_halfCyclotomicModThreeLift hm0 hm3 hζ 1, Nat.card_coprimeModThree_one hm0 hm3]

/-- `Polynomial.halfCyclotomicModThreeLift m ζ 2` has `natDegree` equal to $\varphi(m)/2$. -/
theorem natDegree_halfCyclotomicModThreeLift_two {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    (halfCyclotomicModThreeLift m ζ 2).natDegree = m.totient / 2 := by
  rw [natDegree_halfCyclotomicModThreeLift hm0 hm3 hζ 2, Nat.card_coprimeModThree_two hm0 hm3]

/-- Over $L = \mathrm{eisensteinSubfield}\,m\,K\,\zeta$, the descended half-cyclotomic lifts
factor $\Phi_m(X)$. -/
theorem halfCyclotomicModThreeLift_mul_halfCyclotomicModThreeLift {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    halfCyclotomicModThreeLift m ζ 1 * halfCyclotomicModThreeLift m ζ 2 =
      cyclotomic m (IsCyclotomicExtension.eisensteinSubfield m K ζ) := by
  apply map_injective _ (algebraMap (IsCyclotomicExtension.eisensteinSubfield m K ζ) K).injective
  rw [Polynomial.map_mul, map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ 1,
    map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ 2, map_cyclotomic,
    halfCyclotomicModThree_mul_halfCyclotomicModThree hm0 hm3 hζ]

private lemma isScalarTower_rat_intermediateField {K : Type*} [Field K] [a : Algebra ℚ K]
    (L : IntermediateField ℚ K) : IsScalarTower ℚ L K := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact L.toSubalgebra.isScalarTower_mid

private lemma adjoin_eisensteinSubfield_pow_eq_top {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {k : ℕ} (hk : k.Coprime m) :
    (IntermediateField.adjoin (IsCyclotomicExtension.eisensteinSubfield m K ζ) {ζ ^ k} :
      IntermediateField (IsCyclotomicExtension.eisensteinSubfield m K ζ) K) = ⊤ := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hm1 : 1 < m := (Nat.le_of_dvd hm0 hm3).trans_lt' (by decide)
  let L := IsCyclotomicExtension.eisensteinSubfield m K ζ
  have : IsScalarTower ℚ L K := isScalarTower_rat_intermediateField L
  have hζ_mem : ζ ∈ IntermediateField.adjoin L {ζ ^ k} := by
    let c : ℕ := (ZMod.unitOfCoprime k hk)⁻¹.val.val
    have hck : (k * c) % m = 1 := by
      have hu : ((k : ZMod m) * (c : ZMod m)) = 1 := by
        have huc : ((ZMod.unitOfCoprime k hk : (ZMod m)ˣ) : ZMod m) = (k : ZMod m) := by simp
        have huc' : (((ZMod.unitOfCoprime k hk)⁻¹ : (ZMod m)ˣ) : ZMod m) = (c : ZMod m) := by
          simp [c]
        rw [← huc, ← huc', Units.mul_inv]
      have hval := congrArg ZMod.val hu
      rwa [← Nat.cast_one (R := ZMod m), ZMod.val_natCast_of_lt hm1, ← Nat.cast_mul,
        ZMod.val_natCast] at hval
    have hpow : (ζ ^ k) ^ c = ζ := by
      rw [← pow_mul, ← pow_mod_eq_pow_of_pow_eq_one hζ.pow_eq_one, hck, pow_one]
    have hmem : (ζ ^ k) ^ c ∈ IntermediateField.adjoin L {ζ ^ k} :=
      pow_mem (IntermediateField.mem_adjoin_simple_self L (ζ ^ k)) c
    rwa [hpow] at hmem
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_top, eq_top_iff]
  have hK_top : IntermediateField.adjoin ℚ {ζ} = (⊤ : IntermediateField ℚ K) := by
    rw [hζ.adjoin_singleton_eq_adjoin_nth_roots, eq_top_iff]
    intro x _
    exact Algebra.adjoin_le (fun b hb ↦ IntermediateField.subset_adjoin ℚ _ hb)
      ((IsCyclotomicExtension.iff_singleton m ℚ K).mp inferInstance |>.2 x)
  rwa [← hK_top, IntermediateField.adjoin_simple_le_iff]

private lemma minpoly_eisensteinSubfield_pow_aux {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {r k : ℕ} (hk : k ∈ Nat.coprimeModThree m r)
    (hr : #(Nat.coprimeModThree m r) = m.totient / 2) :
    minpoly (IsCyclotomicExtension.eisensteinSubfield m K ζ) (ζ ^ k) =
      halfCyclotomicModThreeLift m ζ r := by
  let L := IsCyclotomicExtension.eisensteinSubfield m K ζ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : FiniteDimensional L K := Module.Finite.right ℚ L K
  have hint : IsIntegral L (ζ ^ k) := Algebra.IsIntegral.isIntegral _
  have hk_cop : k.Coprime m := (Nat.mem_coprimeModThree.mp hk).2.2.1
  have hdeg_min : (minpoly L (ζ ^ k)).natDegree = m.totient / 2 := by
    rw [← IntermediateField.adjoin.finrank hint,
      adjoin_eisensteinSubfield_pow_eq_top hm0 hm3 hζ hk_cop,
      IntermediateField.finrank_top',
      IsCyclotomicExtension.finrank_eisensteinSubfield_top hm0 hm3 hζ]
  have haeval : aeval (ζ ^ k) (halfCyclotomicModThreeLift m ζ r) = 0 := by
    rw [aeval_def, ← eval_map, map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ r,
      halfCyclotomicModThree_def, eval_prod]
    exact Finset.prod_eq_zero hk (by simp)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_halfCyclotomicModThreeLift hm0 hm3 hζ r) (minpoly.dvd L (ζ ^ k) haeval)
    ((natDegree_halfCyclotomicModThreeLift hm0 hm3 hζ r).trans_le
      (by rw [hr, hdeg_min]))).symm

/-- For every $k \in \mathrm{coprimeModThree}(m, 1)$, `Polynomial.halfCyclotomicModThreeLift
m ζ 1` is the minimal polynomial of $\zeta^k$ over `eisensteinSubfield m K ζ`. -/
theorem minpoly_eisensteinSubfield_pow_of_mem_coprimeModThree_one {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {k : ℕ} (hk : k ∈ Nat.coprimeModThree m 1) :
    minpoly (IsCyclotomicExtension.eisensteinSubfield m K ζ) (ζ ^ k) =
      halfCyclotomicModThreeLift m ζ 1 :=
  minpoly_eisensteinSubfield_pow_aux hm0 hm3 hζ hk (Nat.card_coprimeModThree_one hm0 hm3)

/-- For every $k \in \mathrm{coprimeModThree}(m, 2)$, `Polynomial.halfCyclotomicModThreeLift
m ζ 2` is the minimal polynomial of $\zeta^k$ over `eisensteinSubfield m K ζ`. -/
theorem minpoly_eisensteinSubfield_pow_of_mem_coprimeModThree_two {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {k : ℕ} (hk : k ∈ Nat.coprimeModThree m 2) :
    minpoly (IsCyclotomicExtension.eisensteinSubfield m K ζ) (ζ ^ k) =
      halfCyclotomicModThreeLift m ζ 2 :=
  minpoly_eisensteinSubfield_pow_aux hm0 hm3 hζ hk (Nat.card_coprimeModThree_two hm0 hm3)

/-- `Polynomial.halfCyclotomicModThreeLift m ζ 1` is the minimal polynomial of $\zeta$ over
`eisensteinSubfield m K ζ`. -/
theorem minpoly_eisensteinSubfield_zeta {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    minpoly (IsCyclotomicExtension.eisensteinSubfield m K ζ) ζ =
      halfCyclotomicModThreeLift m ζ 1 := by
  simpa only [pow_one] using minpoly_eisensteinSubfield_pow_of_mem_coprimeModThree_one hm0 hm3 hζ
    (Nat.one_mem_coprimeModThree_one hm0 hm3)

/-- `Polynomial.halfCyclotomicModThreeLift m ζ 2` is the minimal polynomial of $\zeta^{-1}$ over
`eisensteinSubfield m K ζ`. -/
theorem minpoly_eisensteinSubfield_zeta_inv {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m) {K : Type*}
    [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    minpoly (IsCyclotomicExtension.eisensteinSubfield m K ζ) ζ⁻¹ =
      halfCyclotomicModThreeLift m ζ 2 := by
  have hinv : ζ ^ (m - 1) = ζ⁻¹ := by
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0.ne'
    apply mul_right_cancel₀ hζ0
    rw [← pow_succ, Nat.sub_add_cancel hm0, hζ.pow_eq_one, inv_mul_cancel₀ hζ0]
  rw [← hinv]
  exact minpoly_eisensteinSubfield_pow_of_mem_coprimeModThree_two hm0 hm3 hζ
    (Nat.sub_one_mem_coprimeModThree_two hm0 hm3)

/-- `Polynomial.halfCyclotomicModThreeLift m ζ 1` is irreducible over
`eisensteinSubfield m K ζ`. -/
theorem irreducible_halfCyclotomicModThreeLift_one {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    Irreducible (halfCyclotomicModThreeLift m ζ 1) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : FiniteDimensional (IsCyclotomicExtension.eisensteinSubfield m K ζ) K :=
    Module.Finite.right ℚ _ K
  rw [← minpoly_eisensteinSubfield_zeta hm0 hm3 hζ]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)

/-- `Polynomial.halfCyclotomicModThreeLift m ζ 2` is irreducible over
`eisensteinSubfield m K ζ`. -/
theorem irreducible_halfCyclotomicModThreeLift_two {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    Irreducible (halfCyclotomicModThreeLift m ζ 2) := by
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : FiniteDimensional (IsCyclotomicExtension.eisensteinSubfield m K ζ) K :=
    Module.Finite.right ℚ _ K
  rw [← minpoly_eisensteinSubfield_zeta_inv hm0 hm3 hζ]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)

end ModThreeDescent

end Polynomial

namespace IsCyclotomicExtension

section ArbitraryEisensteinTransfer

private lemma algEquiv_eisenstein_of_isPrimitiveRoot {L E : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {3} ℚ L] [Field E] [Algebra ℚ E] [IsCyclotomicExtension {3} ℚ E]
    {ωL : L} (hωL : IsPrimitiveRoot ωL 3) {ωE : E} (hωE : IsPrimitiveRoot ωE 3) :
    ∃ φ : L ≃ₐ[ℚ] E, φ ωL = ωE := by
  obtain ⟨φ₁, hφ₁, -⟩ :=
    hωL.existsUnique_algHom_apply_eq (Polynomial.cyclotomic.irreducible_rat (by decide)) hωE
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {3} ℚ L
  have : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {3} ℚ E
  have hrank : Module.finrank ℚ L = Module.finrank ℚ E := by
    rw [finrank_eisenstein, finrank_eisenstein]
  exact ⟨AlgEquiv.ofBijective φ₁ ⟨φ₁.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ₁.toLinearMap) hrank).mp φ₁.injective⟩, hφ₁⟩

private lemma exists_algEquiv_eisensteinSubfield_aux {E K K₀ : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] [Algebra ℚ K]
    [Field K₀] [Algebra ℚ K₀] {m : ℕ} [NeZero m] (hm3 : 3 ∣ m)
    [IsCyclotomicExtension {m} ℚ K₀] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∃ (φ : eisensteinSubfield m K₀ (IsCyclotomicExtension.zeta m ℚ K₀) ≃ₐ[ℚ] E)
      (ψ : K₀ →ₐ[ℚ] K), ψ (IsCyclotomicExtension.zeta m ℚ K₀) = ζ ∧
      ∀ x : eisensteinSubfield m K₀ (IsCyclotomicExtension.zeta m ℚ K₀),
        algebraMap E K (φ x) = ψ x.val := by
  have hm0 : 0 < m := NeZero.pos m
  let ζ₀ := IsCyclotomicExtension.zeta m ℚ K₀
  have hζ₀ : IsPrimitiveRoot ζ₀ m := IsCyclotomicExtension.zeta_spec m ℚ K₀
  obtain ⟨ψ, hψ, -⟩ :=
    hζ₀.existsUnique_algHom_apply_eq (Polynomial.cyclotomic.irreducible_rat hm0) hζ
  let L₀ := eisensteinSubfield m K₀ ζ₀
  have : IsCyclotomicExtension {3} ℚ L₀ :=
    isCyclotomicExtension_eisensteinSubfield hm0 hm3 hζ₀
  let ω₀ : L₀ := ⟨ζ₀ ^ (m / 3), IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hω₀ : IsPrimitiveRoot ω₀ 3 :=
    (isPrimitiveRoot_pow_div_three hm0 hm3 hζ₀).of_map_of_injective L₀.val.injective
  obtain ⟨ω, hω⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E (Set.mem_singleton 3) (by decide)
  have hωK : IsPrimitiveRoot (algebraMap E K ω) 3 := hω.map_of_injective (algebraMap E K).injective
  have hζK : IsPrimitiveRoot (ζ ^ (m / 3)) 3 := isPrimitiveRoot_pow_div_three hm0 hm3 hζ
  obtain ⟨j, _, hj⟩ := hωK.eq_pow_of_pow_eq_one hζK.pow_eq_one
  have hjE : algebraMap E K (ω ^ j) = ζ ^ (m / 3) := by simpa only [map_pow] using hj
  have hω' : IsPrimitiveRoot (ω ^ j) 3 :=
    (hjE ▸ hζK).of_map_of_injective (algebraMap E K).injective
  obtain ⟨φ, hφ⟩ := algEquiv_eisenstein_of_isPrimitiveRoot hω₀ hω'
  refine ⟨φ, ψ, hψ, fun ⟨x, hx⟩ ↦ ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    change algebraMap E K (φ ω₀) = ψ (ζ₀ ^ (m / 3))
    rw [hφ, hjE, map_pow, hψ]
  | algebraMap q =>
    have hqL : (⟨algebraMap ℚ K₀ q, algebraMap_mem L₀ q⟩ : L₀) = algebraMap ℚ L₀ q := by
      ext; simp [eq_ratCast]
    change algebraMap E K (φ ⟨algebraMap ℚ K₀ q, algebraMap_mem L₀ q⟩) = ψ (algebraMap ℚ K₀ q)
    rw [hqL, AlgEquiv.commutes, AlgHom.commutes, eq_ratCast, eq_ratCast, map_ratCast]
  | add a b ha_mem hb_mem ha hb =>
    change algebraMap E K (φ (⟨a, ha_mem⟩ + ⟨b, hb_mem⟩)) = ψ (a + b)
    rw [map_add, map_add, map_add, ha, hb]
  | mul a b ha_mem hb_mem ha hb =>
    change algebraMap E K (φ (⟨a, ha_mem⟩ * ⟨b, hb_mem⟩)) = ψ (a * b)
    rw [map_mul, map_mul, map_mul, ha, hb]
  | inv a ha_mem ha =>
    change algebraMap E K (φ (⟨a, ha_mem⟩⁻¹)) = ψ a⁻¹
    rw [map_inv₀, map_inv₀, map_inv₀, ha]

private lemma exists_cyclotomic_split_eisenstein_aux {E K K₀ : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] [Field K₀] [Algebra ℚ K₀]
    {m : ℕ} [NeZero m] (hm3 : 3 ∣ m) [IsCyclotomicExtension {m} ℚ K₀] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    ∃ F₁ F₂ : E[X],
      F₁.Monic ∧ F₂.Monic ∧ Irreducible F₁ ∧ Irreducible F₂ ∧
      F₁.natDegree = m.totient / 2 ∧ F₂.natDegree = m.totient / 2 ∧
      F₁ * F₂ = Polynomial.cyclotomic m E ∧
      F₁.map (algebraMap E K) = Polynomial.halfCyclotomicModThree ζ m 1 ∧
      F₂.map (algebraMap E K) = Polynomial.halfCyclotomicModThree ζ m 2 := by
  have hm0 : 0 < m := NeZero.pos m
  have hEchar : CharZero E := (RingHom.charZero_iff (algebraMap ℚ E).injective).mp inferInstance
  have : CharZero K := (RingHom.charZero_iff (algebraMap E K).injective).mp hEchar
  have : Algebra ℚ K := DivisionRing.toRatAlgebra
  let ζ₀ := IsCyclotomicExtension.zeta m ℚ K₀
  have hζ₀ : IsPrimitiveRoot ζ₀ m := IsCyclotomicExtension.zeta_spec m ℚ K₀
  obtain ⟨φ, ψ, hψ, hcompat⟩ :=
    exists_algEquiv_eisensteinSubfield_aux (E := E) (K := K) (K₀ := K₀) hm3 hζ
  let L₁ := Polynomial.halfCyclotomicModThreeLift m ζ₀ 1
  let L₂ := Polynomial.halfCyclotomicModThreeLift m ζ₀ 2
  have hcomp : (algebraMap E K).comp φ.toRingHom =
      ψ.toRingHom.comp (algebraMap (eisensteinSubfield m K₀ ζ₀) K₀) := by ext x; exact hcompat x
  refine ⟨L₁.map φ.toRingHom, L₂.map φ.toRingHom,
    (Polynomial.monic_halfCyclotomicModThreeLift hm0 hm3 hζ₀ 1).map φ.toRingHom,
    (Polynomial.monic_halfCyclotomicModThreeLift hm0 hm3 hζ₀ 2).map φ.toRingHom,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show L₁.map φ.toRingHom = Polynomial.mapEquiv φ.toRingEquiv L₁ from rfl,
      MulEquiv.irreducible_iff]
    exact Polynomial.irreducible_halfCyclotomicModThreeLift_one hm0 hm3 hζ₀
  · rw [show L₂.map φ.toRingHom = Polynomial.mapEquiv φ.toRingEquiv L₂ from rfl,
      MulEquiv.irreducible_iff]
    exact Polynomial.irreducible_halfCyclotomicModThreeLift_two hm0 hm3 hζ₀
  · rw [(Polynomial.monic_halfCyclotomicModThreeLift hm0 hm3 hζ₀ 1).natDegree_map,
      Polynomial.natDegree_halfCyclotomicModThreeLift_one hm0 hm3 hζ₀]
  · rw [(Polynomial.monic_halfCyclotomicModThreeLift hm0 hm3 hζ₀ 2).natDegree_map,
      Polynomial.natDegree_halfCyclotomicModThreeLift_two hm0 hm3 hζ₀]
  · rw [← Polynomial.map_mul,
      Polynomial.halfCyclotomicModThreeLift_mul_halfCyclotomicModThreeLift hm0 hm3 hζ₀,
      Polynomial.map_cyclotomic]
  · rw [Polynomial.map_map, hcomp, ← Polynomial.map_map,
      Polynomial.map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ₀ 1,
      Polynomial.map_halfCyclotomicModThree]
    change Polynomial.halfCyclotomicModThree (ψ ζ₀) m 1 = _; rw [hψ]
  · rw [Polynomial.map_map, hcomp, ← Polynomial.map_map,
      Polynomial.map_algebraMap_halfCyclotomicModThreeLift hm0 hm3 hζ₀ 2,
      Polynomial.map_halfCyclotomicModThree]
    change Polynomial.halfCyclotomicModThree (ψ ζ₀) m 2 = _; rw [hψ]

/-- **Arbitrary Eisenstein splitting theorem**: for any level-$3$ cyclotomic extension
$E/\mathbb{Q}$, any $m > 0$ with $3 \mid m$, and any primitive $m$-th root of unity $\zeta$ in an
$E$-field $K$, $\Phi_m(X) \in E[X]$ splits into two monic irreducible polynomials
$F_1, F_2 \in E[X]$ of degree $\varphi(m)/2$ whose images in $K[X]$ are
`Polynomial.halfCyclotomicModThree ζ m 1` and `Polynomial.halfCyclotomicModThree ζ m 2`. -/
theorem exists_cyclotomic_split_eisenstein {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∃ F₁ F₂ : E[X],
      F₁.Monic ∧ F₂.Monic ∧ Irreducible F₁ ∧ Irreducible F₂ ∧
      F₁.natDegree = m.totient / 2 ∧ F₂.natDegree = m.totient / 2 ∧
      F₁ * F₂ = Polynomial.cyclotomic m E ∧
      F₁.map (algebraMap E K) = Polynomial.halfCyclotomicModThree ζ m 1 ∧
      F₂.map (algebraMap E K) = Polynomial.halfCyclotomicModThree ζ m 2 := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact exists_cyclotomic_split_eisenstein_aux (K₀ := CyclotomicField m ℚ) hm3 hζ

/-- Over any level-$3$ cyclotomic extension $E/\mathbb{Q}$, for $m > 0$ with $3 \mid m$ and a
primitive $m$-th root $\zeta$ in an $E$-field $K$, mapping `minpoly E ζ` to $K[X]$ gives
`Polynomial.halfCyclotomicModThree ζ m 1`. -/
theorem map_algebraMap_minpoly_eisenstein {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    (minpoly E ζ).map (algebraMap E K) = Polynomial.halfCyclotomicModThree ζ m 1 := by
  obtain ⟨F₁, _, hF₁_monic, _, hF₁_irred, _, _, _, _, hF₁_map, _⟩ :=
    exists_cyclotomic_split_eisenstein (E := E) hm0 hm3 hζ
  have haeval : Polynomial.aeval ζ F₁ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hF₁_map,
      Polynomial.halfCyclotomicModThree_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Nat.one_mem_coprimeModThree_one hm0 hm3) (by simp)
  rw [(minpoly.eq_of_irreducible_of_monic hF₁_irred haeval hF₁_monic).symm, hF₁_map]

/-- Over any level-$3$ cyclotomic extension $E/\mathbb{Q}$, for $m > 0$ with $3 \mid m$ and a
primitive $m$-th root $\zeta$ in an $E$-field $K$, if $P \in E[X]$ vanishes at $\zeta$, then
$P(\zeta^k) = 0$ for every $k \in \mathrm{coprimeModThree}(m, 1)$. -/
theorem aeval_pow_eq_zero_of_mem_coprimeModThree_one {E K : Type*} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] [Field K] [Algebra E K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : 3 ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {P : E[X]}
    (hP : Polynomial.aeval ζ P = 0) {k : ℕ} (hk : k ∈ Nat.coprimeModThree m 1) :
    Polynomial.aeval (ζ ^ k) P = 0 := by
  obtain ⟨Q, rfl⟩ := minpoly.dvd E ζ hP
  have haeval : Polynomial.aeval (ζ ^ k) (minpoly E ζ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      map_algebraMap_minpoly_eisenstein hm0 hm3 hζ,
      Polynomial.halfCyclotomicModThree_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hk (by simp)
  rw [map_mul, haeval, zero_mul]

end ArbitraryEisensteinTransfer

end IsCyclotomicExtension

namespace Complex

section EisensteinWrappers

private lemma isCyclotomicExtension_complex_exp_three :
    IsCyclotomicExtension {3} ℚ
      (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)}) := by
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by decide)
  exact hω.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- Over $E = \mathbb{Q}(e^{2\pi i/3}) \subseteq \mathbb{C}$, if $m > 0$ with $3 \mid m$,
$\zeta \in \mathbb{C}$ is a primitive $m$-th root of unity, and $P \in E[X]$ satisfies
$P(\zeta) = 0$, then $P(\zeta^k) = 0$ for every $k \in \mathrm{coprimeModThree}(m, 1)$. -/
theorem aeval_pow_eq_zero_of_mem_coprimeModThree_one {m : ℕ} (hm0 : 0 < m) (hm3 : 3 ∣ m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {P : (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)})[X]}
    (hP : Polynomial.aeval ζ P = 0) {k : ℕ} (hk : k ∈ Nat.coprimeModThree m 1) :
    Polynomial.aeval (ζ ^ k) P = 0 := by
  have := isCyclotomicExtension_complex_exp_three
  exact IsCyclotomicExtension.aeval_pow_eq_zero_of_mem_coprimeModThree_one hm0 hm3 hζ hP hk

/-- Over $E = \mathbb{Q}(e^{2\pi i/3}) \subseteq \mathbb{C}$, if $3 \nmid m$,
$\zeta \in \mathbb{C}$ is a primitive $m$-th root of unity, and $P \in E[X]$ satisfies
$P(\zeta) = 0$, then $P(\zeta^{-1}) = 0$. -/
theorem aeval_inv_eq_zero_of_not_three_dvd {m : ℕ} (hm : ¬ 3 ∣ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m)
    {P : (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)})[X]}
    (hP : Polynomial.aeval ζ P = 0) :
    Polynomial.aeval ζ⁻¹ P = 0 := by
  have := isCyclotomicExtension_complex_exp_three
  exact IsCyclotomicExtension.aeval_inv_eq_zero_of_not_three_dvd hm hζ hP

end EisensteinWrappers

end Complex

namespace IsCyclotomicExtension

section Witnesses

/-- Concrete irreducibility witness: $\Phi_4(X)$ is irreducible over every level-$3$ cyclotomic
field $E/\mathbb{Q}$. -/
theorem irreducible_cyclotomic_four_of_eisenstein (E : Type*) [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {3} ℚ E] : Irreducible (Polynomial.cyclotomic 4 E) :=
  irreducible_cyclotomic_of_not_three_dvd (by decide)

/-- Concrete `[Nontrivial]` irreducibility witness on `CyclotomicField 3 ℚ`: $\Phi_4(X)$ stays
irreducible over `CyclotomicField 3 ℚ`. -/
theorem irreducible_cyclotomic_four_cyclotomicField_three :
    Irreducible (Polynomial.cyclotomic 4 (CyclotomicField 3 ℚ)) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact irreducible_cyclotomic_four_of_eisenstein (CyclotomicField 3 ℚ)

/-- Explicit split of $\Phi_6(X) = (X + \omega)(X + \omega^2)$ over any field $E$ containing a
primitive $3$-rd root of unity $\omega \in E$. -/
theorem cyclotomic_six_eq_mul_of_isPrimitiveRoot {E : Type*} [Field E]
    {ω : E} (hω : IsPrimitiveRoot ω 3) :
    Polynomial.cyclotomic 6 E =
      (Polynomial.X + Polynomial.C ω) * (Polynomial.X + Polynomial.C (ω ^ 2)) := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    simpa [Polynomial.cyclotomic_three] using hω.isRoot_cyclotomic (by decide)
  have hcyc : Polynomial.cyclotomic 6 E = Polynomial.X ^ 2 - Polynomial.X + 1 := by
    simp [Polynomial.cyclotomic_six, sub_eq_add_neg]
  have hsum' : ω + ω ^ 2 = -1 := by linear_combination hsum
  calc Polynomial.cyclotomic 6 E
      = Polynomial.X ^ 2 + Polynomial.C (ω + ω ^ 2) * Polynomial.X + Polynomial.C (ω * ω ^ 2) := by
          rw [hcyc, hsum', show ω * ω ^ 2 = ω ^ 3 by ring, hω.pow_eq_one, map_neg, map_one]; ring
    _ = (Polynomial.X + Polynomial.C ω) * (Polynomial.X + Polynomial.C (ω ^ 2)) := by
          simp only [map_add, map_mul]; ring

/-- Concrete `[Nontrivial]` splitting witness on `CyclotomicField 6 ℚ`: $\Phi_6$ is reducible
over $L = \mathrm{eisensteinSubfield}\,6\,\mathbb{Q}(\zeta_6)\,\zeta_6$ and factors into two
monic irreducible linear polynomials (`natDegree = 1 = φ(6)/2`). -/
theorem halfCyclotomicModThreeLift_six_witness :
    ∃ ζ : CyclotomicField 6 ℚ,
      IsPrimitiveRoot ζ 6 ∧
      ¬ Irreducible (Polynomial.cyclotomic 6 (eisensteinSubfield 6 (CyclotomicField 6 ℚ) ζ)) ∧
      Irreducible (Polynomial.halfCyclotomicModThreeLift 6 ζ 1) ∧
      Irreducible (Polynomial.halfCyclotomicModThreeLift 6 ζ 2) ∧
      (Polynomial.halfCyclotomicModThreeLift 6 ζ 1).natDegree = 1 ∧
      (Polynomial.halfCyclotomicModThreeLift 6 ζ 2).natDegree = 1 ∧
      Polynomial.halfCyclotomicModThreeLift 6 ζ 1 *
        Polynomial.halfCyclotomicModThreeLift 6 ζ 2 =
        Polynomial.cyclotomic 6 (eisensteinSubfield 6 (CyclotomicField 6 ℚ) ζ) := by
  have : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  let ζ := zeta 6 ℚ (CyclotomicField 6 ℚ)
  have hζ : IsPrimitiveRoot ζ 6 := zeta_spec 6 ℚ (CyclotomicField 6 ℚ)
  have hm3 : 3 ∣ 6 := by decide
  have : IsCyclotomicExtension {3} ℚ (eisensteinSubfield 6 (CyclotomicField 6 ℚ) ζ) :=
    isCyclotomicExtension_eisensteinSubfield (by decide) hm3 hζ
  refine ⟨ζ, hζ, not_irreducible_cyclotomic_of_three_dvd hm3,
    Polynomial.irreducible_halfCyclotomicModThreeLift_one (by decide) hm3 hζ,
    Polynomial.irreducible_halfCyclotomicModThreeLift_two (by decide) hm3 hζ, ?_, ?_,
    Polynomial.halfCyclotomicModThreeLift_mul_halfCyclotomicModThreeLift (by decide) hm3 hζ⟩
  · rw [Polynomial.natDegree_halfCyclotomicModThreeLift_one (by decide) hm3 hζ]; decide
  · rw [Polynomial.natDegree_halfCyclotomicModThreeLift_two (by decide) hm3 hζ]; decide

/-- Explicit split of $\Phi_9(X) = (X^3 - \omega)(X^3 - \omega^2)$ over any field $E$ containing a
primitive $3$-rd root of unity $\omega \in E$. -/
theorem cyclotomic_nine_eq_mul_of_isPrimitiveRoot {E : Type*} [Field E]
    {ω : E} (hω : IsPrimitiveRoot ω 3) :
    Polynomial.cyclotomic 9 E =
      (Polynomial.X ^ 3 - Polynomial.C ω) * (Polynomial.X ^ 3 - Polynomial.C (ω ^ 2)) := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    simpa [Polynomial.cyclotomic_three] using hω.isRoot_cyclotomic (by decide)
  have hcyc : Polynomial.cyclotomic 9 E = Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := E) (n := 1) Nat.prime_three
    norm_num at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hsum' : -(ω + ω ^ 2) = 1 := by linear_combination -hsum
  calc Polynomial.cyclotomic 9 E
      = Polynomial.X ^ 6 + Polynomial.C (-(ω + ω ^ 2)) * Polynomial.X ^ 3 +
          Polynomial.C (ω * ω ^ 2) := by
          rw [hcyc, hsum', show ω * ω ^ 2 = ω ^ 3 by ring, hω.pow_eq_one, map_one]; ring
    _ = (Polynomial.X ^ 3 - Polynomial.C ω) * (Polynomial.X ^ 3 - Polynomial.C (ω ^ 2)) := by
          simp only [map_neg, map_add, map_mul]; ring

/-- Concrete `[Nontrivial]` splitting witness on `CyclotomicField 9 ℚ`: $\Phi_9$ is reducible
over $L = \mathrm{eisensteinSubfield}\,9\,\mathbb{Q}(\zeta_9)\,\zeta_9$ and factors into two
monic irreducible cubics (`natDegree = 3 = φ(9)/2`), while `Nat.coprimeModThree 9 1 = {1, 4, 7}`. -/
theorem halfCyclotomicModThreeLift_nine_witness :
    ∃ ζ : CyclotomicField 9 ℚ,
      IsPrimitiveRoot ζ 9 ∧
      Nat.coprimeModThree 9 1 = {1, 4, 7} ∧
      ¬ Irreducible (Polynomial.cyclotomic 9 (eisensteinSubfield 9 (CyclotomicField 9 ℚ) ζ)) ∧
      Irreducible (Polynomial.halfCyclotomicModThreeLift 9 ζ 1) ∧
      Irreducible (Polynomial.halfCyclotomicModThreeLift 9 ζ 2) ∧
      (Polynomial.halfCyclotomicModThreeLift 9 ζ 1).natDegree = 3 ∧
      (Polynomial.halfCyclotomicModThreeLift 9 ζ 2).natDegree = 3 ∧
      Polynomial.halfCyclotomicModThreeLift 9 ζ 1 *
        Polynomial.halfCyclotomicModThreeLift 9 ζ 2 =
        Polynomial.cyclotomic 9 (eisensteinSubfield 9 (CyclotomicField 9 ℚ) ζ) := by
  have : IsCyclotomicExtension {9} ℚ (CyclotomicField 9 ℚ) :=
    CyclotomicField.isCyclotomicExtension 9 ℚ
  let ζ := zeta 9 ℚ (CyclotomicField 9 ℚ)
  have hζ : IsPrimitiveRoot ζ 9 := zeta_spec 9 ℚ (CyclotomicField 9 ℚ)
  have hm3 : 3 ∣ 9 := by decide
  have : IsCyclotomicExtension {3} ℚ (eisensteinSubfield 9 (CyclotomicField 9 ℚ) ζ) :=
    isCyclotomicExtension_eisensteinSubfield (by decide) hm3 hζ
  refine ⟨ζ, hζ, by decide, not_irreducible_cyclotomic_of_three_dvd hm3,
    Polynomial.irreducible_halfCyclotomicModThreeLift_one (by decide) hm3 hζ,
    Polynomial.irreducible_halfCyclotomicModThreeLift_two (by decide) hm3 hζ, ?_, ?_,
    Polynomial.halfCyclotomicModThreeLift_mul_halfCyclotomicModThreeLift (by decide) hm3 hζ⟩
  · rw [Polynomial.natDegree_halfCyclotomicModThreeLift_one (by decide) hm3 hζ]; decide
  · rw [Polynomial.natDegree_halfCyclotomicModThreeLift_two (by decide) hm3 hζ]; decide

end Witnesses

end IsCyclotomicExtension
