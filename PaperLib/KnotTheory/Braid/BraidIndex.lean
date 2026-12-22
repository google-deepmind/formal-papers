module

public import PaperLib.KnotTheory.Braid.HalfTwist
public import PaperLib.KnotTheory.Braid.RibbonFramed
public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks

import PaperLib.KnotTheory.Braid.HomflySkein

/-!
# Braid Index, Morton's Bennequin Bound, and the Morton–Franks–Williams Inequality

Braid index on `MarkovBraid` and `MarkovQuotient`, extremal HOMFLY $a$-exponents and $a$-spread
over arbitrary coefficient fields, iterated right-handed trefoil braids, Morton's crossing-writhe
support bounds, Morton's upper bound on Bennequin's self-linking number, the Morton–Franks–Williams
inequality, exact braid indices of classical links, and surjectivity of the knot braid index.

## Main declarations

- `PaperLib.MarkovBraid.braidIndex`, `PaperLib.MarkovQuotient.braidIndex`,
  `PaperLib.MarkovBraid.homflyMinExp`, `PaperLib.MarkovBraid.homflyMaxExp`,
  `PaperLib.MarkovBraid.homflySpread`, `PaperLib.MarkovBraid.iteratedTrefoil`.
- `PaperLib.MarkovBraid.coeff_homfly_eq_zero_of_lt`,
  `PaperLib.MarkovBraid.coeff_homfly_eq_zero_of_gt`,
  `PaperLib.MarkovBraid.coeff_reducedHomfly_eq_zero_of_lt`,
  `PaperLib.MarkovBraid.coeff_reducedHomfly_eq_zero_of_gt`,
  `PaperLib.MarkovEquiv.selfLinking_le_neg_homflyMaxExp_sub_one`,
  `PaperLib.MarkovBraid.homflyMaxExp_sub_homflyMinExp_le_two_mul_braidIndex_sub_one`,
  `PaperLib.MarkovBraid.homflySpread_add_two_le_two_mul_braidIndex`.
- `PaperLib.MarkovBraid.braidIndex_twoStrand_odd`,
  `PaperLib.MarkovBraid.braidIndex_figureEightBraid`,
  `PaperLib.MarkovBraid.braidIndex_grannyKnot`, `PaperLib.MarkovBraid.braidIndex_squareKnot`,
  `PaperLib.MarkovBraid.braidIndex_borromeanBraid`,
  `PaperLib.MarkovBraid.braidIndex_iteratedTrefoil`,
  `PaperLib.MarkovBraid.exists_isKnot_braidIndex_eq`.
-/

public noncomputable section

open scoped LaurentPolynomial Pointwise

namespace PaperLib

open TauCeti

/-! ### Braid index on Markov braids and Markov equivalence classes -/

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup BraidGroup

/-- The **braid index** `bi(β)` of a Markov braid `β`: the minimum strand count `s(γ)` over all
`γ` with `MarkovEquiv β γ`. -/
def braidIndex (β : MarkovBraid) : ℕ := sInf (strands '' {γ : MarkovBraid | MarkovEquiv β γ})

/-- Defining equation for `MarkovBraid.braidIndex`. -/
theorem braidIndex_def (β : MarkovBraid) :
    braidIndex β = sInf (strands '' {γ : MarkovBraid | MarkovEquiv β γ}) := (rfl)

private theorem strands_image_markovEquiv_nonempty (β : MarkovBraid) :
    (strands '' {γ : MarkovBraid | MarkovEquiv β γ}).Nonempty :=
  ⟨strands β, β, MarkovEquiv.refl β, rfl⟩

/-- Every Markov class contains a minimal-strand representative realizing `braidIndex`. -/
theorem exists_markovEquiv_strands_eq_braidIndex (β : MarkovBraid) :
    ∃ γ : MarkovBraid, MarkovEquiv β γ ∧ strands γ = braidIndex β := by
  obtain ⟨γ, hγ, hstr⟩ := Nat.sInf_mem (strands_image_markovEquiv_nonempty β)
  exact ⟨γ, hγ, hstr⟩

/-- If `MarkovEquiv β γ`, then `braidIndex β ≤ strands γ`. -/
theorem braidIndex_le_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidIndex β ≤ strands γ := Nat.sInf_le ⟨γ, h, rfl⟩

/-- The braid index of `β` never exceeds its own strand count `strands β`. -/
theorem braidIndex_le_strands (β : MarkovBraid) : braidIndex β ≤ strands β :=
  braidIndex_le_of_markovEquiv (MarkovEquiv.refl β)

/-- Lower-bound characterization of `MarkovBraid.braidIndex`: `m ≤ braidIndex β` if and only if
every `γ` Markov equivalent to `β` has at least `m` strands. -/
theorem le_braidIndex_iff {β : MarkovBraid} {m : ℕ} :
    m ≤ braidIndex β ↔ ∀ γ : MarkovBraid, MarkovEquiv β γ → m ≤ strands γ := by
  refine ⟨fun hm γ hγ ↦ hm.trans (braidIndex_le_of_markovEquiv hγ), fun h ↦ ?_⟩
  obtain ⟨γ, hγ, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β
  exact hstr ▸ h γ hγ

/-- Equality characterization of `MarkovBraid.braidIndex`: `braidIndex β = m` if and only if some
Markov-equivalent representative has `m` strands and every Markov-equivalent representative has at
least `m` strands. -/
theorem braidIndex_eq_iff {β : MarkovBraid} {m : ℕ} :
    braidIndex β = m ↔
      (∃ γ : MarkovBraid, MarkovEquiv β γ ∧ strands γ = m) ∧
        ∀ γ : MarkovBraid, MarkovEquiv β γ → m ≤ strands γ := by
  refine ⟨?_, fun ⟨⟨γ, hγ, hs⟩, hle⟩ ↦
    le_antisymm (hs ▸ braidIndex_le_of_markovEquiv hγ) (le_braidIndex_iff.mpr hle)⟩
  rintro rfl
  exact ⟨exists_markovEquiv_strands_eq_braidIndex β, le_braidIndex_iff.mp le_rfl⟩

/-- The closure component count `c(β)` is bounded above by the braid index `bi(β)`. -/
theorem componentCount_le_braidIndex (β : MarkovBraid) : β.componentCount ≤ braidIndex β :=
  le_braidIndex_iff.mpr fun γ hγ ↦ hγ.componentCount_eq ▸ componentCount_le_strands γ

/-- Every Markov braid has braid index at least `1`. -/
theorem one_le_braidIndex (β : MarkovBraid) : 1 ≤ braidIndex β :=
  β.componentCount_pos.trans_le (componentCount_le_braidIndex β)

/-- Every Markov braid has positive braid index. -/
theorem braidIndex_pos (β : MarkovBraid) : 0 < braidIndex β := one_le_braidIndex β

end MarkovBraid
/-- Markov equivalence preserves the braid index. -/
theorem MarkovEquiv.braidIndex_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.braidIndex β = MarkovBraid.braidIndex γ :=
  le_antisymm
    (MarkovBraid.le_braidIndex_iff.mpr fun _ h' ↦
      MarkovBraid.braidIndex_le_of_markovEquiv (h.trans h'))
    (MarkovBraid.le_braidIndex_iff.mpr fun _ h' ↦
      MarkovBraid.braidIndex_le_of_markovEquiv (h.symm.trans h'))

namespace MarkovQuotient

/-- The **braid index** descended to Markov equivalence classes in `MarkovQuotient`. -/
def braidIndex : MarkovQuotient → ℕ :=
  Quotient.lift MarkovBraid.braidIndex fun _ _ h ↦ MarkovEquiv.braidIndex_eq h

/-- Defining equation for `MarkovQuotient.braidIndex`. -/
theorem braidIndex_def :
    braidIndex = Quotient.lift MarkovBraid.braidIndex fun _ _ h ↦
      MarkovEquiv.braidIndex_eq h := (rfl)

/-- Evaluating `MarkovQuotient.braidIndex` on the quotient class of a Markov braid. -/
@[simp, grind =] theorem braidIndex_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).braidIndex = MarkovBraid.braidIndex β := (rfl)

end MarkovQuotient

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup BraidGroup

/-- The `(n + 1)`-strand trivial braid `(n, 1)` has exact braid index `n + 1`. -/
@[simp] theorem braidIndex_one (n : ℕ) : braidIndex ⟨n, 1⟩ = n + 1 :=
  le_antisymm ((braidIndex_le_strands ⟨n, 1⟩).trans_eq (strands_mk n 1))
    (by simpa using componentCount_le_braidIndex ⟨n, 1⟩)

/-- A Markov braid has braid index `1` if and only if it is Markov equivalent to `⟨0, 1⟩`. -/
theorem braidIndex_eq_one_iff {β : MarkovBraid} : braidIndex β = 1 ↔ MarkovEquiv β ⟨0, 1⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [MarkovEquiv.braidIndex_eq h, braidIndex_one]⟩
  obtain ⟨⟨n, g⟩, hmeq, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β
  rw [strands_mk, h] at hstr
  obtain rfl : n = 0 := by omega
  rwa [BraidGroup.eq_one_of_le_one le_rfl g] at hmeq

/-- Mirror reflection preserves the braid index. -/
@[simp] theorem braidIndex_mirror (β : MarkovBraid) : braidIndex β.mirror = braidIndex β := by
  apply le_antisymm
  · obtain ⟨γ, hγ, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β
    exact (braidIndex_le_of_markovEquiv hγ.mirror).trans (by rw [strands_mirror, hstr])
  · obtain ⟨γ, hγ, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β.mirror
    have hγ' : MarkovEquiv β γ.mirror := by simpa using hγ.mirror
    exact (braidIndex_le_of_markovEquiv hγ').trans (by rw [strands_mirror, hstr])

/-- Orientation reversal preserves the braid index. -/
@[simp] theorem braidIndex_reverse (β : MarkovBraid) : braidIndex β.reverse = braidIndex β := by
  apply le_antisymm
  · obtain ⟨γ, hγ, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β
    exact (braidIndex_le_of_markovEquiv hγ.reverse).trans (by rw [strands_reverse, hstr])
  · obtain ⟨γ, hγ, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β.reverse
    have hγ' : MarkovEquiv β γ.reverse := by simpa using hγ.reverse
    exact (braidIndex_le_of_markovEquiv hγ').trans (by rw [strands_reverse, hstr])

/-- Strand reversal preserves the braid index. -/
@[simp] theorem braidIndex_strandRev (β : MarkovBraid) :
    braidIndex (strandRev β) = braidIndex β :=
  MarkovEquiv.braidIndex_eq (markovEquiv_strandRev β)

private theorem strands_disjointUnion (β₁ β₂ : MarkovBraid) :
    strands (β₁.disjointUnion β₂) = strands β₁ + strands β₂ := by
  rw [strands_def, strands_def, strands_def, predStrands_disjointUnion]; omega

private theorem strands_connectedSum_add_one (β₁ β₂ : MarkovBraid) :
    strands (β₁.connectedSum β₂) + 1 = strands β₁ + strands β₂ := by
  rw [strands_def, strands_def, strands_def, predStrands_connectedSum]; omega

/-- Subadditivity of the braid index under disjoint union:
`bi(β₁ ⊔ β₂) ≤ bi(β₁) + bi(β₂)`. -/
theorem braidIndex_disjointUnion_le (β₁ β₂ : MarkovBraid) :
    braidIndex (β₁.disjointUnion β₂) ≤ braidIndex β₁ + braidIndex β₂ := by
  obtain ⟨γ₁, h₁, hs₁⟩ := exists_markovEquiv_strands_eq_braidIndex β₁
  obtain ⟨γ₂, h₂, hs₂⟩ := exists_markovEquiv_strands_eq_braidIndex β₂
  exact (braidIndex_le_of_markovEquiv (MarkovEquiv.disjointUnion h₁ h₂)).trans_eq
    (by rw [strands_disjointUnion, hs₁, hs₂])

/-- Upper bound on the braid index of a connected sum in terms of factor strand counts:
`bi(β₁ # β₂) + 1 ≤ s(β₁) + s(β₂)`. -/
theorem braidIndex_connectedSum_add_one_le (β₁ β₂ : MarkovBraid) :
    braidIndex (β₁.connectedSum β₂) + 1 ≤ strands β₁ + strands β₂ :=
  (Nat.add_le_add_right (braidIndex_le_strands _) 1).trans_eq (strands_connectedSum_add_one β₁ β₂)

/-! ### Extremal HOMFLY $a$-exponents, $a$-spread, and iterated trefoil braids -/

section LaurentSupportHelpers
private theorem coeff_mul_min_add_min {R : Type*} [CommRing R] {p q : R[T;T⁻¹]}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.min' hp + q.coeff.support.min' hq) =
      p.coeff (p.coeff.support.min' hp) * q.coeff (q.coeff.support.min' hq) := by
  refine AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun {a b} ha hb hab ↦ ?_
  have hpa := Finset.min'_le _ a ha; have hqb := Finset.min'_le _ b hb
  exact ⟨by omega, by omega⟩

private theorem coeff_mul_max_add_max {R : Type*} [CommRing R] {p q : R[T;T⁻¹]}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.max' hp + q.coeff.support.max' hq) =
      p.coeff (p.coeff.support.max' hp) * q.coeff (q.coeff.support.max' hq) := by
  refine AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun {a b} ha hb hab ↦ ?_
  have hpa := Finset.le_max' _ a ha; have hqb := Finset.le_max' _ b hb
  exact ⟨by omega, by omega⟩

private theorem min'_support_coeff_mul {R : Type*} [CommRing R] [IsDomain R] {p q : R[T;T⁻¹]}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty)
    (hpq : (p * q).coeff.support.Nonempty) :
    (p * q).coeff.support.min' hpq = p.coeff.support.min' hp + q.coeff.support.min' hq := by
  refine le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ?_))
    (Finset.le_min' _ _ _ fun k hk ↦ ?_)
  · rw [coeff_mul_min_add_min hp hq]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hp))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hq))
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk)
    exact add_le_add (Finset.min'_le _ a ha) (Finset.min'_le _ b hb)

private theorem max'_support_coeff_mul {R : Type*} [CommRing R] [IsDomain R] {p q : R[T;T⁻¹]}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty)
    (hpq : (p * q).coeff.support.Nonempty) :
    (p * q).coeff.support.max' hpq = p.coeff.support.max' hp + q.coeff.support.max' hq := by
  refine le_antisymm (Finset.max'_le _ _ _ fun k hk ↦ ?_)
    (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr ?_))
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk)
    exact add_le_add (Finset.le_max' _ a ha) (Finset.le_max' _ b hb)
  · rw [coeff_mul_max_add_max hp hq]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hp))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hq))

private theorem coeff_homflyMirrorEquiv_eq_zero_iff {R : Type*} [CommRing R]
    (P : LaurentPolynomial (LaurentPolynomial R)) (j : ℤ) :
    (KnotTheory.homflyMirrorEquiv R P).coeff j = 0 ↔ P.coeff (-j) = 0 := by
  have haux : ∀ Q : LaurentPolynomial (LaurentPolynomial R), ∀ i : ℤ,
      Q.coeff (-i) = 0 → (KnotTheory.homflyMirrorEquiv R Q).coeff i = 0 := fun Q i h ↦ by
    ext k; rw [KnotTheory.coeff_homflyMirrorEquiv, h, AddMonoidAlgebra.coeff_zero,
      zero_apply, mul_zero]
  refine ⟨fun h ↦ ?_, haux P j⟩
  have h' := haux (KnotTheory.homflyMirrorEquiv R P) (-j) (by rwa [neg_neg])
  rwa [KnotTheory.homflyMirrorEquiv_apply_apply] at h'

end LaurentSupportHelpers

section ExtremalHomfly

open TauCeti.KnotTheory KnotTheory _root_.LaurentPolynomial

/-- For every field `K` and Markov braid `β`, the $a$-exponent support of `β.reducedHomfly K` is
nonempty because `β.reducedHomfly K ≠ 0`. -/
theorem support_coeff_reducedHomfly_nonempty (K : Type*) [Field K] (β : MarkovBraid) :
    (β.reducedHomfly K).coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h ↦
    reducedHomfly_ne_zero K β (AddMonoidAlgebra.coeff_inj.mp (by simpa using h))

/-- The **minimum HOMFLY $a$-exponent** $E_{\min}^K(\beta) \in \mathbb{Z}$ of $P_K(\beta)$. -/
def homflyMinExp (K : Type*) [Field K] (β : MarkovBraid) : ℤ :=
  (β.reducedHomfly K).coeff.support.min' (support_coeff_reducedHomfly_nonempty K β)

/-- Defining equation for `MarkovBraid.homflyMinExp`. -/
theorem homflyMinExp_def (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMinExp K β =
      (β.reducedHomfly K).coeff.support.min' (support_coeff_reducedHomfly_nonempty K β) := (rfl)

/-- The **maximum HOMFLY $a$-exponent** $E_{\max}^K(\beta) \in \mathbb{Z}$ of $P_K(\beta)$. -/
def homflyMaxExp (K : Type*) [Field K] (β : MarkovBraid) : ℤ :=
  (β.reducedHomfly K).coeff.support.max' (support_coeff_reducedHomfly_nonempty K β)

/-- Defining equation for `MarkovBraid.homflyMaxExp`. -/
theorem homflyMaxExp_def (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMaxExp K β =
      (β.reducedHomfly K).coeff.support.max' (support_coeff_reducedHomfly_nonempty K β) := (rfl)

/-- For every field `K` and Markov braid `β`, `homflyMinExp K β ≤ homflyMaxExp K β`. -/
theorem homflyMinExp_le_homflyMaxExp (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMinExp K β ≤ homflyMaxExp K β := Finset.min'_le _ _ (Finset.max'_mem _ _)

/-- The **HOMFLY $a$-spread** $\mathrm{sp}_a^K(\beta) \in \mathbb{N}$ of `β`, defined as
`(homflyMaxExp K β - homflyMinExp K β).toNat`, guarded by `homflyMinExp_le_homflyMaxExp` and
`natCast_homflySpread` so `Int.toNat` does not clamp. -/
def homflySpread (K : Type*) [Field K] (β : MarkovBraid) : ℕ :=
  (homflyMaxExp K β - homflyMinExp K β).toNat

/-- Defining equation for `MarkovBraid.homflySpread`. -/
theorem homflySpread_def (K : Type*) [Field K] (β : MarkovBraid) :
    homflySpread K β = (homflyMaxExp K β - homflyMinExp K β).toNat := (rfl)

/-- Explicit `Int.toNat` non-clamping law: casting `homflySpread K β` to `ℤ` recovers
`homflyMaxExp K β - homflyMinExp K β` without truncation. -/
@[simp] theorem natCast_homflySpread (K : Type*) [Field K] (β : MarkovBraid) :
    (homflySpread K β : ℤ) = homflyMaxExp K β - homflyMinExp K β :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (homflyMinExp_le_homflyMaxExp K β))

/-- The coefficient of $a^{E_{\min}^K(\beta)}$ in $P_K(\beta)$ is nonzero. -/
theorem coeff_reducedHomfly_homflyMinExp_ne_zero (K : Type*) [Field K] (β : MarkovBraid) :
    (β.reducedHomfly K).coeff (homflyMinExp K β) ≠ 0 :=
  Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)

/-- The coefficient of $a^{E_{\max}^K(\beta)}$ in $P_K(\beta)$ is nonzero. -/
theorem coeff_reducedHomfly_homflyMaxExp_ne_zero (K : Type*) [Field K] (β : MarkovBraid) :
    (β.reducedHomfly K).coeff (homflyMaxExp K β) ≠ 0 :=
  Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)

/-- Every nonzero $a$-coefficient of $P_K(\beta)$ has exponent at least `homflyMinExp K β`. -/
theorem homflyMinExp_le_of_coeff_ne_zero {K : Type*} [Field K] {β : MarkovBraid} {k : ℤ}
    (hk : (β.reducedHomfly K).coeff k ≠ 0) : homflyMinExp K β ≤ k :=
  Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hk)

/-- Every nonzero $a$-coefficient of $P_K(\beta)$ has exponent at most `homflyMaxExp K β`. -/
theorem le_homflyMaxExp_of_coeff_ne_zero {K : Type*} [Field K] {β : MarkovBraid} {k : ℤ}
    (hk : (β.reducedHomfly K).coeff k ≠ 0) : k ≤ homflyMaxExp K β :=
  Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hk)

/-- Every $a$-exponent strictly below `homflyMinExp K β` has zero coefficient in $P_K(\beta)$. -/
theorem coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp {K : Type*} [Field K] {β : MarkovBraid}
    {k : ℤ} (hk : k < homflyMinExp K β) : (β.reducedHomfly K).coeff k = 0 := by
  by_contra hne; exact hk.not_ge (homflyMinExp_le_of_coeff_ne_zero hne)

/-- Every $a$-exponent strictly above `homflyMaxExp K β` has zero coefficient in $P_K(\beta)$. -/
theorem coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt {K : Type*} [Field K] {β : MarkovBraid}
    {k : ℤ} (hk : homflyMaxExp K β < k) : (β.reducedHomfly K).coeff k = 0 := by
  by_contra hne; exact hk.not_ge (le_homflyMaxExp_of_coeff_ne_zero hne)

private theorem homflyMinExp_eq_of_coeff (K : Type*) [Field K] {β : MarkovBraid} {m : ℤ}
    (hmem : (β.reducedHomfly K).coeff m ≠ 0)
    (hlow : ∀ k : ℤ, k < m → (β.reducedHomfly K).coeff k = 0) : homflyMinExp K β = m := by
  refine le_antisymm (homflyMinExp_le_of_coeff_ne_zero hmem) ?_
  by_contra hlt; exact coeff_reducedHomfly_homflyMinExp_ne_zero K β (hlow _ (lt_of_not_ge hlt))

private theorem homflyMaxExp_eq_of_coeff (K : Type*) [Field K] {β : MarkovBraid} {M : ℤ}
    (hmem : (β.reducedHomfly K).coeff M ≠ 0)
    (hhigh : ∀ k : ℤ, M < k → (β.reducedHomfly K).coeff k = 0) : homflyMaxExp K β = M := by
  refine le_antisymm ?_ (le_homflyMaxExp_of_coeff_ne_zero hmem)
  by_contra hgt; exact coeff_reducedHomfly_homflyMaxExp_ne_zero K β (hhigh _ (lt_of_not_ge hgt))

end ExtremalHomfly
/-- The **iterated right-handed trefoil braids** $\mathcal{T}_r$ ($r \in \mathbb{N}$), defined
recursively by $\mathcal{T}_0 = (0, 1)$ and $\mathcal{T}_{r+1} = \mathcal{T}_r \# \beta_2(3)$ on
$r + 1$ strands. -/
def iteratedTrefoil : ℕ → MarkovBraid
  | 0 => ⟨0, 1⟩
  | r + 1 => (iteratedTrefoil r).connectedSum (twoStrand 3)

/-- The `0`-th iterated trefoil is the trivial `1`-strand unknot braid `⟨0, 1⟩`. -/
@[simp, grind =] theorem iteratedTrefoil_zero : iteratedTrefoil 0 = ⟨0, 1⟩ := (rfl)

/-- Inductive step defining `iteratedTrefoil (r + 1)` as the connected sum with `twoStrand 3`. -/
@[simp, grind =] theorem iteratedTrefoil_succ (r : ℕ) :
    iteratedTrefoil (r + 1) = (iteratedTrefoil r).connectedSum (twoStrand 3) := (rfl)

/-- The predecessor strand count of `iteratedTrefoil r` is `r`. -/
@[simp, grind =] theorem predStrands_iteratedTrefoil : ∀ r : ℕ, (iteratedTrefoil r).predStrands = r
  | 0 => rfl
  | r + 1 => by rw [iteratedTrefoil_succ, predStrands_connectedSum,
      predStrands_iteratedTrefoil r, predStrands_twoStrand]

/-- The strand count of `iteratedTrefoil r` is `r + 1`. -/
@[simp, grind =] theorem strands_iteratedTrefoil (r : ℕ) :
    strands (iteratedTrefoil r) = r + 1 := by rw [strands_def, predStrands_iteratedTrefoil]

end MarkovBraid

/-! ### Invariance, symmetry, and connected-sum additivity of extremal HOMFLY exponents -/

/-- Markov equivalence preserves the minimum HOMFLY $a$-exponent. -/
theorem MarkovEquiv.homflyMinExp_eq (K : Type*) [Field K] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : MarkovBraid.homflyMinExp K β = MarkovBraid.homflyMinExp K γ := by
  simp only [MarkovBraid.homflyMinExp_def, h.reducedHomfly_eq K]

/-- Markov equivalence preserves the maximum HOMFLY $a$-exponent. -/
theorem MarkovEquiv.homflyMaxExp_eq (K : Type*) [Field K] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : MarkovBraid.homflyMaxExp K β = MarkovBraid.homflyMaxExp K γ := by
  simp only [MarkovBraid.homflyMaxExp_def, h.reducedHomfly_eq K]

/-- Markov equivalence preserves the HOMFLY $a$-spread. -/
theorem MarkovEquiv.homflySpread_eq (K : Type*) [Field K] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : MarkovBraid.homflySpread K β = MarkovBraid.homflySpread K γ := by
  rw [MarkovBraid.homflySpread_def, MarkovBraid.homflySpread_def, MarkovEquiv.homflyMaxExp_eq K h,
    MarkovEquiv.homflyMinExp_eq K h]

namespace MarkovBraid
open TauCeti.MarkovBraid

/-- Mirror law for the minimum HOMFLY $a$-exponent:
$E_{\min}^K(\beta^*) = -E_{\max}^K(\beta)$. -/
@[simp] theorem homflyMinExp_mirror (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMinExp K β.mirror = -homflyMaxExp K β := by
  refine homflyMinExp_eq_of_coeff K ?_ fun k hk ↦ ?_
  · rw [reducedHomfly_mirror, ne_eq, coeff_homflyMirrorEquiv_eq_zero_iff, neg_neg]
    exact coeff_reducedHomfly_homflyMaxExp_ne_zero K β
  · rw [reducedHomfly_mirror, coeff_homflyMirrorEquiv_eq_zero_iff]
    exact coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt (by omega)

/-- Mirror law for the maximum HOMFLY $a$-exponent:
$E_{\max}^K(\beta^*) = -E_{\min}^K(\beta)$. -/
@[simp] theorem homflyMaxExp_mirror (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMaxExp K β.mirror = -homflyMinExp K β := by
  refine homflyMaxExp_eq_of_coeff K ?_ fun k hk ↦ ?_
  · rw [reducedHomfly_mirror, ne_eq, coeff_homflyMirrorEquiv_eq_zero_iff, neg_neg]
    exact coeff_reducedHomfly_homflyMinExp_ne_zero K β
  · rw [reducedHomfly_mirror, coeff_homflyMirrorEquiv_eq_zero_iff]
    exact coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp (by omega)

/-- Mirror reflection preserves the HOMFLY $a$-spread:
$\mathrm{sp}_a^K(\beta^*) = \mathrm{sp}_a^K(\beta)$. -/
@[simp] theorem homflySpread_mirror (K : Type*) [Field K] (β : MarkovBraid) :
    homflySpread K β.mirror = homflySpread K β := by
  apply Int.natCast_inj.mp
  rw [natCast_homflySpread, natCast_homflySpread, homflyMaxExp_mirror, homflyMinExp_mirror]; ring

/-- Orientation reversal preserves the minimum HOMFLY $a$-exponent. -/
@[simp] theorem homflyMinExp_reverse (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMinExp K β.reverse = homflyMinExp K β := by
  simp only [homflyMinExp_def, reducedHomfly_reverse]

/-- Orientation reversal preserves the maximum HOMFLY $a$-exponent. -/
@[simp] theorem homflyMaxExp_reverse (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMaxExp K β.reverse = homflyMaxExp K β := by
  simp only [homflyMaxExp_def, reducedHomfly_reverse]

/-- Orientation reversal preserves the HOMFLY $a$-spread. -/
@[simp] theorem homflySpread_reverse (K : Type*) [Field K] (β : MarkovBraid) :
    homflySpread K β.reverse = homflySpread K β := by
  rw [homflySpread_def, homflySpread_def, homflyMaxExp_reverse, homflyMinExp_reverse]

/-- Connected-sum additivity of the minimum HOMFLY $a$-exponent over every field $K$:
$E_{\min}^K(\beta_1 \# \beta_2) = E_{\min}^K(\beta_1) + E_{\min}^K(\beta_2)$. -/
@[simp] theorem homflyMinExp_connectedSum (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    homflyMinExp K (β₁.connectedSum β₂) = homflyMinExp K β₁ + homflyMinExp K β₂ := by
  have hmul := min'_support_coeff_mul
    (support_coeff_reducedHomfly_nonempty K β₁) (support_coeff_reducedHomfly_nonempty K β₂)
    (by rw [← reducedHomfly_connectedSum]
        exact support_coeff_reducedHomfly_nonempty K (β₁.connectedSum β₂))
  simpa only [homflyMinExp_def, reducedHomfly_connectedSum] using hmul

/-- Connected-sum additivity of the maximum HOMFLY $a$-exponent over every field $K$:
$E_{\max}^K(\beta_1 \# \beta_2) = E_{\max}^K(\beta_1) + E_{\max}^K(\beta_2)$. -/
@[simp] theorem homflyMaxExp_connectedSum (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    homflyMaxExp K (β₁.connectedSum β₂) = homflyMaxExp K β₁ + homflyMaxExp K β₂ := by
  have hmul := max'_support_coeff_mul
    (support_coeff_reducedHomfly_nonempty K β₁) (support_coeff_reducedHomfly_nonempty K β₂)
    (by rw [← reducedHomfly_connectedSum]
        exact support_coeff_reducedHomfly_nonempty K (β₁.connectedSum β₂))
  simpa only [homflyMaxExp_def, reducedHomfly_connectedSum] using hmul

/-- Connected-sum additivity of the HOMFLY $a$-spread over every field $K$:
$\mathrm{sp}_a^K(\beta_1 \# \beta_2) = \mathrm{sp}_a^K(\beta_1) + \mathrm{sp}_a^K(\beta_2)$. -/
@[simp] theorem homflySpread_connectedSum (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    homflySpread K (β₁.connectedSum β₂) = homflySpread K β₁ + homflySpread K β₂ := by
  apply Int.natCast_inj.mp
  rw [Nat.cast_add, natCast_homflySpread, natCast_homflySpread, natCast_homflySpread,
    homflyMaxExp_connectedSum, homflyMinExp_connectedSum]; ring

/-- Minimum HOMFLY $a$-exponent of any one-strand braid is `0`. -/
@[simp] theorem homflyMinExp_one_strand (K : Type*) [Field K] (b : BraidGroup 1) :
    homflyMinExp K ⟨0, b⟩ = 0 := by
  refine homflyMinExp_eq_of_coeff K ?_ fun k hk ↦ ?_
  · rw [reducedHomfly_one_strand, ← _root_.LaurentPolynomial.T_zero,
      _root_.LaurentPolynomial.T_apply]; simp
  · rw [reducedHomfly_one_strand, ← _root_.LaurentPolynomial.T_zero,
      _root_.LaurentPolynomial.T_apply, ite_eq_right_iff]; omega

/-- Maximum HOMFLY $a$-exponent of any one-strand braid is `0`. -/
@[simp] theorem homflyMaxExp_one_strand (K : Type*) [Field K] (b : BraidGroup 1) :
    homflyMaxExp K ⟨0, b⟩ = 0 := by
  refine homflyMaxExp_eq_of_coeff K ?_ fun k hk ↦ ?_
  · rw [reducedHomfly_one_strand, ← _root_.LaurentPolynomial.T_zero,
      _root_.LaurentPolynomial.T_apply]; simp
  · rw [reducedHomfly_one_strand, ← _root_.LaurentPolynomial.T_zero,
      _root_.LaurentPolynomial.T_apply, ite_eq_right_iff]; omega

/-- HOMFLY $a$-spread of any one-strand braid is `0`. -/
@[simp] theorem homflySpread_one_strand (K : Type*) [Field K] (b : BraidGroup 1) :
    homflySpread K ⟨0, b⟩ = 0 := by
  rw [homflySpread_def, homflyMaxExp_one_strand, homflyMinExp_one_strand, sub_self]; rfl

/-! ### Morton's $a$-degree bound, Bennequin's self-linking bound, and MFW inequality -/

section MortonMFW

open TauCeti.BraidGroup BraidGroup MonoidAlgebra TauCeti.KnotTheory KnotTheory
  _root_.LaurentPolynomial
private def mortonBand (K : Type*) [Field K] (m : ℕ) :
    Submodule (LaurentPolynomial K) (LaurentPolynomial (LaurentPolynomial K)) where
  carrier := {Q | ∀ k : ℤ, (m : ℤ) < k.natAbs → Q.coeff k = 0}
  zero_mem' _ _ := by simp
  add_mem' {p q} hp hq k hk := by
    rw [AddMonoidAlgebra.coeff_add, add_apply, hp k hk, hq k hk, add_zero]
  smul_mem' c p hp k hk := by rw [smul_eq_C_mul, coeff_C_mul, hp k hk, mul_zero]

private theorem T_mul_mem_mortonBand (K : Type*) [Field K] {m : ℕ} (s : ℤ)
    {Q : LaurentPolynomial (LaurentPolynomial K)}
    (hs : s.natAbs ≤ 1) (hQ : Q ∈ mortonBand K m) :
    T s * Q ∈ mortonBand K (m + 1) := fun k hk ↦ by
  rw [T_mul, coeff_mul_T]; exact hQ (k - s) (by omega)

private theorem homflyUnknot_mem_mortonBand_one (K : Type*) [Field K] :
    homflyUnknot K ∈ mortonBand K 1 := fun k hk ↦ by
  rw [homflyUnknot_def, sub_mul, mul_comm (T 1), mul_comm (T (-1)),
    AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C_mul, coeff_C_mul, T_apply, T_apply]
  split_ifs <;> [omega; omega; omega; simp]

private theorem homflyUnknot_mul_mem_mortonBand (K : Type*) [Field K] {m : ℕ}
    {Q : LaurentPolynomial (LaurentPolynomial K)} (hQ : Q ∈ mortonBand K m) :
    homflyUnknot K * Q ∈ mortonBand K (m + 1) := by
  have heq : homflyUnknot K * Q =
      (T (-1) : LaurentPolynomial K) • (T 1 * Q) -
        (T (-1) : LaurentPolynomial K) • (T (-1) * Q) := by
    rw [homflyUnknot_def, smul_eq_C_mul, smul_eq_C_mul]; ring
  rw [heq]
  exact sub_mem
    (Submodule.smul_mem _ _ (T_mul_mem_mortonBand K 1 (by decide) hQ))
    (Submodule.smul_mem _ _ (T_mul_mem_mortonBand K (-1) (by decide) hQ))

private def mortonMap (K : Type*) [Field K] (n : ℕ) :
    (LaurentPolynomial K)[BraidGroup (n + 1)] →ₗ[LaurentPolynomial K]
      LaurentPolynomial (LaurentPolynomial K) :=
  Finsupp.linearCombination (LaurentPolynomial K)
    (fun g : BraidGroup (n + 1) ↦ T (BraidGroup.writhe g) * MarkovBraid.homfly K ⟨n, g⟩) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (LaurentPolynomial K)).toLinearMap

private theorem mortonMap_single (K : Type*) [Field K] (n : ℕ) (g : BraidGroup (n + 1))
    (r : LaurentPolynomial K) :
    mortonMap K n (single g r) =
      r • (T (BraidGroup.writhe g) * MarkovBraid.homfly K ⟨n, g⟩) := by
  simp [mortonMap, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]

private theorem T_writhe_mul_homfly_mem_mortonBand (K : Type*) [Field K] :
    ∀ (n : ℕ) (g : BraidGroup (n + 1)),
      T (BraidGroup.writhe g) * MarkovBraid.homfly K ⟨n, g⟩ ∈ mortonBand K (n + 1)
  | 0, g => by
    rw [BraidGroup.eq_one_of_le_one le_rfl g, BraidGroup.writhe_one, T_zero, one_mul,
      MarkovBraid.homfly_one, pow_one]
    exact homflyUnknot_mem_mortonBand_one K
  | n + 1, g => by
    suffices h : BraidGroup.strandSpan (LaurentPolynomial K) n ⊔
        BraidGroup.heckeSkein (LaurentPolynomial K) (T 1) (n + 2) ≤
        (mortonBand K (n + 2)).comap (mortonMap K (n + 1)) by
      rw [BraidGroup.strandSpan_sup_heckeSkein_eq_top] at h
      have hg : single g (1 : LaurentPolynomial K) ∈
          (mortonBand K (n + 2)).comap (mortonMap K (n + 1)) := h Submodule.mem_top
      rwa [Submodule.mem_comap, mortonMap_single, one_smul] at hg
    refine sup_le ((BraidGroup.strandSpan_le_iff _).mpr ⟨fun d ↦ ?_, fun d e ↦ ?_⟩)
      ((BraidGroup.heckeSkein_le_iff _ _).mpr fun b c i ↦ ?_) <;> rw [Submodule.mem_comap]
    · rw [mortonMap_single, one_smul, BraidGroup.writhe_strandIncl,
        MarkovBraid.homfly_strandIncl, mul_left_comm]
      exact homflyUnknot_mul_mem_mortonBand K (T_writhe_mul_homfly_mem_mortonBand K n d)
    · rw [mortonMap_single, one_smul]
      have hmeq : MarkovEquiv
          ⟨n + 1, strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e⟩ ⟨n, e * d⟩ := by
        simpa using markovEquiv_strandIncl_mul_sigma_last_zpow_mul_strandIncl d e 1
      have hw : BraidGroup.writhe
          (strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e) =
          1 + BraidGroup.writhe (e * d) := by
        simp only [BraidGroup.writhe_mul, BraidGroup.writhe_strandIncl, BraidGroup.writhe_sigma]
        ring
      rw [hmeq.homfly_eq K, hw, T_add, mul_assoc]
      exact T_mul_mem_mortonBand K 1 (by decide) (T_writhe_mul_homfly_mem_mortonBand K n (e * d))
    · rw [BraidGroup.heckeRelator_def, map_sub, map_sub, mortonMap_single, mortonMap_single,
        mortonMap_single, one_smul, one_smul, smul_eq_C_mul]
      have hwp : BraidGroup.writhe (b * sigma (n := n + 2) i * c) =
          BraidGroup.writhe (b * c) + 1 := by
        simp only [BraidGroup.writhe_mul, BraidGroup.writhe_sigma]; ring
      have hwn : BraidGroup.writhe (b * (sigma (n := n + 2) i)⁻¹ * c) =
          BraidGroup.writhe (b * c) + (-1) := by
        simp only [BraidGroup.writhe_mul, BraidGroup.writhe_inv, BraidGroup.writhe_sigma]; ring
      have hsk := MarkovBraid.homfly_skein K b c i
      have h0 : T (BraidGroup.writhe (b * sigma (n := n + 2) i * c)) *
            MarkovBraid.homfly K ⟨n + 1, b * sigma (n := n + 2) i * c⟩ -
          T (BraidGroup.writhe (b * (sigma (n := n + 2) i)⁻¹ * c)) *
            MarkovBraid.homfly K ⟨n + 1, b * (sigma (n := n + 2) i)⁻¹ * c⟩ -
          C (T 1) * (T (BraidGroup.writhe (b * c)) * MarkovBraid.homfly K ⟨n + 1, b * c⟩) = 0 := by
        rw [hwp, hwn, T_add, T_add]; linear_combination T (BraidGroup.writhe (b * c)) * hsk
      rw [h0]; exact zero_mem _

/-- **Morton's lower $a$-support bound for unreduced HOMFLY**: every $a$-exponent strictly below
$-w(\beta) - s(\beta)$ has coefficient zero in $\widetilde{P}_K(\beta)$. -/
theorem coeff_homfly_eq_zero_of_lt (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : k < -writhe β - strands β) : (β.homfly K).coeff k = 0 := by
  rcases β with ⟨n, g⟩; rw [writhe_mk, strands_mk] at hk
  have hmem := T_writhe_mul_homfly_mem_mortonBand K n g (k + BraidGroup.writhe g) (by omega)
  rwa [T_mul, coeff_mul_T, add_sub_cancel_right] at hmem

/-- **Morton's upper $a$-support bound for unreduced HOMFLY**: every $a$-exponent strictly above
$-w(\beta) + s(\beta)$ has coefficient zero in $\widetilde{P}_K(\beta)$. -/
theorem coeff_homfly_eq_zero_of_gt (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : -writhe β + strands β < k) : (β.homfly K).coeff k = 0 := by
  rcases β with ⟨n, g⟩; rw [writhe_mk, strands_mk] at hk
  have hmem := T_writhe_mul_homfly_mem_mortonBand K n g (k + BraidGroup.writhe g) (by omega)
  rwa [T_mul, coeff_mul_T, add_sub_cancel_right] at hmem

/-- Coefficient of $a^j$ in `homflyUnknot K * P`: multiplying by the unknot HOMFLY factor
$(a - a^{-1}) z^{-1}$ yields $z^{-1} P_{j - 1} - z^{-1} P_{j + 1}$. -/
theorem coeff_homflyUnknot_mul (K : Type*) [Field K]
    (P : LaurentPolynomial (LaurentPolynomial K)) (j : ℤ) :
    (homflyUnknot K * P).coeff j = T (-1) * P.coeff (j - 1) - T (-1) * P.coeff (j + 1) := by
  have heq : homflyUnknot K * P = C (T (-1)) * (T 1 * P) - C (T (-1)) * (T (-1) * P) := by
    rw [homflyUnknot_def]; ring
  rw [heq, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C_mul, coeff_C_mul,
    T_mul 1 P, coeff_mul_T, T_mul (-1) P, coeff_mul_T, sub_neg_eq_add]

/-- **Morton's lower bound on the minimum HOMFLY $a$-exponent**:
$-w(\beta) - (s(\beta) - 1) \le E_{\min}^K(\beta)$. -/
theorem neg_writhe_sub_strands_add_one_le_homflyMinExp (K : Type*) [Field K] (β : MarkovBraid) :
    -writhe β - ((strands β : ℤ) - 1) ≤ homflyMinExp K β := by
  by_contra hlt
  have h0 : (β.homfly K).coeff (homflyMinExp K β - 1) = 0 :=
    coeff_homfly_eq_zero_of_lt K β (by omega)
  rw [← homflyUnknot_mul_reducedHomfly, coeff_homflyUnknot_mul,
    coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp (k := homflyMinExp K β - 1 - 1) (by omega),
    mul_zero, zero_sub, sub_add_cancel, neg_eq_zero] at h0
  exact mul_ne_zero (isUnit_T (R := K) (-1)).ne_zero
    (coeff_reducedHomfly_homflyMinExp_ne_zero K β) h0

/-- **Morton's upper bound on the maximum HOMFLY $a$-exponent**:
$E_{\max}^K(\beta) \le -w(\beta) + (s(\beta) - 1)$. -/
theorem homflyMaxExp_le_neg_writhe_add_strands_sub_one (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMaxExp K β ≤ -writhe β + ((strands β : ℤ) - 1) := by
  by_contra hgt
  have h0 : (β.homfly K).coeff (homflyMaxExp K β + 1) = 0 :=
    coeff_homfly_eq_zero_of_gt K β (by omega)
  rw [← homflyUnknot_mul_reducedHomfly, coeff_homflyUnknot_mul, add_sub_cancel_right,
    coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt (k := homflyMaxExp K β + 1 + 1) (by omega),
    mul_zero, sub_zero] at h0
  exact mul_ne_zero (isUnit_T (R := K) (-1)).ne_zero
    (coeff_reducedHomfly_homflyMaxExp_ne_zero K β) h0

/-- **Morton's lower $a$-support bound for reduced HOMFLY**: every $a$-exponent strictly below
$-w(\beta) - n$ (where $\beta = (n, b)$ has $s(\beta) = n + 1$) has coefficient zero in
$P_K(\beta)$. -/
theorem coeff_reducedHomfly_eq_zero_of_lt (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : k < -writhe β - β.predStrands) : (β.reducedHomfly K).coeff k = 0 := by
  have hmin := neg_writhe_sub_strands_add_one_le_homflyMinExp K β; rw [strands_def] at hmin
  exact coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp (by omega)

/-- **Morton's upper $a$-support bound for reduced HOMFLY**: every $a$-exponent strictly above
$-w(\beta) + n$ (where $\beta = (n, b)$ has $s(\beta) = n + 1$) has coefficient zero in
$P_K(\beta)$. -/
theorem coeff_reducedHomfly_eq_zero_of_gt (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : -writhe β + β.predStrands < k) : (β.reducedHomfly K).coeff k = 0 := by
  have hmax := homflyMaxExp_le_neg_writhe_add_strands_sub_one K β; rw [strands_def] at hmax
  exact coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt (by omega)

end MortonMFW

end MarkovBraid
/-- **Morton's upper bound on Bennequin's self-linking number**: for every Markov-equivalent
representative `γ` of `β` and every field `K`,
`MarkovBraid.selfLinking γ ≤ -MarkovBraid.homflyMaxExp K β - 1`. -/
theorem MarkovEquiv.selfLinking_le_neg_homflyMaxExp_sub_one (K : Type*) [Field K]
    {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovBraid.selfLinking γ ≤ -MarkovBraid.homflyMaxExp K β - 1 := by
  have hmax := MarkovBraid.homflyMaxExp_le_neg_writhe_add_strands_sub_one K γ
  rw [← MarkovEquiv.homflyMaxExp_eq K h] at hmax; rw [MarkovBraid.selfLinking_def]; omega

/-- Mirror-dual Morton–Bennequin bound: for every Markov-equivalent representative `γ` of `β` and
every field `K`, `-MarkovBraid.writhe γ - MarkovBraid.strands γ ≤
MarkovBraid.homflyMinExp K β - 1`. -/
theorem MarkovEquiv.neg_writhe_sub_strands_le_homflyMinExp_sub_one (K : Type*) [Field K]
    {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    -MarkovBraid.writhe γ - MarkovBraid.strands γ ≤ MarkovBraid.homflyMinExp K β - 1 := by
  have hmin := MarkovBraid.neg_writhe_sub_strands_add_one_le_homflyMinExp K γ
  rw [← MarkovEquiv.homflyMinExp_eq K h] at hmin; omega

namespace MarkovBraid
open TauCeti.MarkovBraid
private def iterNegStabilize (β : MarkovBraid) : ℕ → MarkovBraid
  | 0 => β
  | t + 1 =>
    ⟨(iterNegStabilize β t).predStrands + 1,
      BraidGroup.strandIncl (iterNegStabilize β t).braid *
        (BraidGroup.sigma (Fin.last (iterNegStabilize β t).predStrands))⁻¹⟩

private theorem markovEquiv_iterNegStabilize (β : MarkovBraid) :
    ∀ t : ℕ, MarkovEquiv β (iterNegStabilize β t)
  | 0 => MarkovEquiv.refl β
  | t + 1 => (markovEquiv_iterNegStabilize β t).trans
      (IsMarkovMove.stabilizeInv (iterNegStabilize β t).braid).markovEquiv.symm

private theorem selfLinking_iterNegStabilize (β : MarkovBraid) :
    ∀ t : ℕ, selfLinking (iterNegStabilize β t) = selfLinking β - 2 * (t : ℤ)
  | 0 => by change selfLinking β = _; simp
  | t + 1 => by
    change selfLinking ⟨(iterNegStabilize β t).predStrands + 1,
        BraidGroup.strandIncl (iterNegStabilize β t).braid *
          (BraidGroup.sigma (Fin.last (iterNegStabilize β t).predStrands))⁻¹⟩ = _
    rw [selfLinking_stabilizeInv, show (⟨(iterNegStabilize β t).predStrands,
        (iterNegStabilize β t).braid⟩ : MarkovBraid) = iterNegStabilize β t from rfl,
      selfLinking_iterNegStabilize β t]; push_cast; ring

/-- Bennequin's self-linking number is unbounded below on every Markov class: for every `β` and
`M : ℤ`, there exists `γ` Markov equivalent to `β` with `selfLinking γ ≤ M`. -/
theorem exists_markovEquiv_selfLinking_le (β : MarkovBraid) (M : ℤ) :
    ∃ γ : MarkovBraid, MarkovEquiv β γ ∧ selfLinking γ ≤ M := by
  refine ⟨iterNegStabilize β (selfLinking β - M).toNat, markovEquiv_iterNegStabilize β _, ?_⟩
  rw [selfLinking_iterNegStabilize]; omega

/-- **Morton–Franks–Williams inequality** (integer exponent-difference form): for every field `K`
and Markov braid `β`,
$E_{\max}^K(\beta) - E_{\min}^K(\beta) \le 2 (\mathrm{bi}(\beta) - 1)$. -/
theorem homflyMaxExp_sub_homflyMinExp_le_two_mul_braidIndex_sub_one (K : Type*) [Field K]
    (β : MarkovBraid) :
    homflyMaxExp K β - homflyMinExp K β ≤ 2 * ((braidIndex β : ℤ) - 1) := by
  obtain ⟨γ, hγ, hstr⟩ := exists_markovEquiv_strands_eq_braidIndex β
  have hmax := homflyMaxExp_le_neg_writhe_add_strands_sub_one K γ
  have hmin := neg_writhe_sub_strands_add_one_le_homflyMinExp K γ
  rw [← MarkovEquiv.homflyMaxExp_eq K hγ, hstr] at hmax
  rw [← MarkovEquiv.homflyMinExp_eq K hγ, hstr] at hmin; omega

/-- **Morton–Franks–Williams inequality** (natural-number spread form): for every field `K` and
Markov braid `β`, $\mathrm{sp}_a^K(\beta) + 2 \le 2 \, \mathrm{bi}(\beta)$. -/
theorem homflySpread_add_two_le_two_mul_braidIndex (K : Type*) [Field K] (β : MarkovBraid) :
    homflySpread K β + 2 ≤ 2 * braidIndex β := by
  have hmfw := homflyMaxExp_sub_homflyMinExp_le_two_mul_braidIndex_sub_one K β
  rw [← natCast_homflySpread] at hmfw; omega

/-! ### Exact braid indices of classical links and surjectivity of the knot braid index -/

section ClassicalBraidIndices

open TauCeti.BraidGroup BraidGroup _root_.LaurentPolynomial
private theorem coeff_twoStrand_three (K : Type*) [Field K] (k : ℤ) :
    ((twoStrand 3).reducedHomfly K).coeff k =
      (if k = -2 then T 2 else 0) + (if k = -2 then 2 else 0) - (if k = -4 then 1 else 0) := by
  rw [reducedHomfly_twoStrand_three, AddMonoidAlgebra.coeff_sub, sub_apply,
    AddMonoidAlgebra.coeff_add, add_apply, mul_comm (T (-2)), coeff_C_mul,
    show (2 : LaurentPolynomial (LaurentPolynomial K)) = C 2 from rfl, coeff_C_mul,
    T_apply, T_apply]
  split_ifs <;> simp

private theorem coeff_figureEightBraid (K : Type*) [Field K] (k : ℤ) :
    (figureEightBraid.reducedHomfly K).coeff k =
      (if k = 2 then 1 else 0) + (if k = -2 then 1 else 0) -
        (if k = 0 then T 2 else 0) - (if k = 0 then 1 else 0) := by
  rw [reducedHomfly_figureEightBraid,
    show (T 2 + T (-2) - C (T 2) - 1 : LaurentPolynomial (LaurentPolynomial K)) =
      T 2 + T (-2) - C (T 2) - C 1 by rw [map_one],
    AddMonoidAlgebra.coeff_sub, sub_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
    AddMonoidAlgebra.coeff_add, add_apply, T_apply, T_apply, C_apply, C_apply]

/-- Every two-strand braid `twoStrand m` has `2` strands. -/
@[simp] theorem strands_twoStrand (m : ℤ) : strands (twoStrand m) = 2 := by
  rw [strands_def, predStrands_twoStrand]

/-- Every two-strand odd torus knot `twoStrand (2r + 1)` with `1 ≤ r` has exact braid index `2`. -/
theorem braidIndex_twoStrand_odd {r : ℕ} (hr : 1 ≤ r) :
    braidIndex (twoStrand (2 * (r : ℤ) + 1)) = 2 := by
  have hle := (braidIndex_le_strands (twoStrand (2 * (r : ℤ) + 1))).trans_eq (strands_twoStrand _)
  have hge := one_le_braidIndex (twoStrand (2 * (r : ℤ) + 1))
  have hne1 := mt braidIndex_eq_one_iff.mp (not_markovEquiv_twoStrand_odd_unknot hr)
  omega

/-- Every negative two-strand odd torus knot `twoStrand (-(2r + 1))` with `1 ≤ r` has exact braid
index `2`. -/
theorem braidIndex_twoStrand_neg_odd {r : ℕ} (hr : 1 ≤ r) :
    braidIndex (twoStrand (-(2 * (r : ℤ) + 1))) = 2 := by
  rw [← mirror_twoStrand, braidIndex_mirror, braidIndex_twoStrand_odd hr]

/-- The right-handed trefoil `twoStrand 3` has exact braid index `2`. -/
@[simp] theorem braidIndex_twoStrand_three : braidIndex (twoStrand 3) = 2 := by
  simpa using braidIndex_twoStrand_odd (r := 1) le_rfl

/-- The left-handed trefoil `twoStrand (-3)` has exact braid index `2`. -/
@[simp] theorem braidIndex_twoStrand_neg_three : braidIndex (twoStrand (-3)) = 2 := by
  simpa using braidIndex_twoStrand_neg_odd (r := 1) le_rfl

/-- The positive Hopf link `twoStrand 2` has exact braid index `2`. -/
@[simp] theorem braidIndex_twoStrand_two : braidIndex (twoStrand 2) = 2 := by
  have hle := (braidIndex_le_strands (twoStrand 2)).trans_eq (strands_twoStrand 2)
  have hc : (twoStrand 2).componentCount = 2 := by
    rw [componentCount_twoStrand]; simp [show ¬ Odd (2 : ℤ) by decide]
  have hge : 2 ≤ braidIndex (twoStrand 2) := hc ▸ componentCount_le_braidIndex (twoStrand 2)
  omega

/-- The negative Hopf link `twoStrand (-2)` has exact braid index `2`. -/
@[simp] theorem braidIndex_twoStrand_neg_two : braidIndex (twoStrand (-2)) = 2 := by
  rw [← mirror_twoStrand, braidIndex_mirror, braidIndex_twoStrand_two]

/-- Minimum HOMFLY $a$-exponent of `twoStrand 3`: $E_{\min}^K(\beta_2(3)) = -4$. -/
@[simp] theorem homflyMinExp_twoStrand_three (K : Type*) [Field K] :
    homflyMinExp K (twoStrand 3) = -4 := by
  refine homflyMinExp_eq_of_coeff K (by rw [coeff_twoStrand_three]; norm_num) fun k hk ↦ ?_
  rw [coeff_twoStrand_three]; split_ifs <;> [omega; omega; omega; simp]

/-- Maximum HOMFLY $a$-exponent of `twoStrand 3`: $E_{\max}^K(\beta_2(3)) = -2$. -/
@[simp] theorem homflyMaxExp_twoStrand_three (K : Type*) [Field K] :
    homflyMaxExp K (twoStrand 3) = -2 := by
  refine homflyMaxExp_eq_of_coeff K ?_ fun k hk ↦ ?_
  · intro h; have hk := congrArg (fun p : LaurentPolynomial K ↦ p.coeff 2) h
    rw [coeff_twoStrand_three] at hk; norm_num at hk
  · rw [coeff_twoStrand_three]; split_ifs <;> [omega; omega; omega; simp]

/-- HOMFLY $a$-spread of `twoStrand 3`: $\mathrm{sp}_a^K(\beta_2(3)) = 2$. -/
@[simp] theorem homflySpread_twoStrand_three (K : Type*) [Field K] :
    homflySpread K (twoStrand 3) = 2 := by
  rw [homflySpread_def, homflyMaxExp_twoStrand_three, homflyMinExp_twoStrand_three]; rfl

/-- Minimum HOMFLY $a$-exponent of `figureEightBraid`: $E_{\min}^K(E) = -2$. -/
@[simp] theorem homflyMinExp_figureEightBraid (K : Type*) [Field K] :
    homflyMinExp K figureEightBraid = -2 := by
  refine homflyMinExp_eq_of_coeff K (by rw [coeff_figureEightBraid]; norm_num) fun k hk ↦ ?_
  rw [coeff_figureEightBraid]; split_ifs <;> try omega
  simp

/-- Maximum HOMFLY $a$-exponent of `figureEightBraid`: $E_{\max}^K(E) = 2$. -/
@[simp] theorem homflyMaxExp_figureEightBraid (K : Type*) [Field K] :
    homflyMaxExp K figureEightBraid = 2 := by
  refine homflyMaxExp_eq_of_coeff K (by rw [coeff_figureEightBraid]; norm_num) fun k hk ↦ ?_
  rw [coeff_figureEightBraid]; split_ifs <;> try omega
  simp

/-- HOMFLY $a$-spread of `figureEightBraid`: $\mathrm{sp}_a^K(E) = 4$. -/
@[simp] theorem homflySpread_figureEightBraid (K : Type*) [Field K] :
    homflySpread K figureEightBraid = 4 := by
  rw [homflySpread_def, homflyMaxExp_figureEightBraid, homflyMinExp_figureEightBraid]; rfl

/-- The figure-eight knot braid `figureEightBraid` has exact braid index `3`. -/
@[simp] theorem braidIndex_figureEightBraid : braidIndex figureEightBraid = 3 := by
  have hle := (braidIndex_le_strands figureEightBraid).trans_eq
    (by rw [strands_def, predStrands_figureEightBraid])
  have hmfw := homflySpread_add_two_le_two_mul_braidIndex ℚ figureEightBraid
  rw [homflySpread_figureEightBraid] at hmfw; omega

/-- The three-strand figure-eight presentation `⟨2, ((σ₀)⁻¹ * σ₁)²⟩` has exact braid index `3`. -/
theorem braidIndex_sigma_inv_mul_sigma_sq :
    braidIndex ⟨2, ((BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 1) ^ 2⟩ = 3 := by
  have hmir : (⟨2, ((sigma (n := 3) 0)⁻¹ * sigma 1) ^ 2⟩ : MarkovBraid) =
      figureEightBraid.mirror := by rw [figureEightBraid_def, mirror_mk]; simp [sq, mul_assoc]
  rw [hmir, braidIndex_mirror, braidIndex_figureEightBraid]

/-- The granny knot braid `grannyKnot` has exact braid index `3`. -/
@[simp] theorem braidIndex_grannyKnot : braidIndex grannyKnot = 3 := by
  have hle := (braidIndex_le_strands grannyKnot).trans_eq
    (by rw [strands_def, predStrands_grannyKnot])
  have hsp : homflySpread ℚ grannyKnot = 4 := by
    rw [grannyKnot_def, homflySpread_connectedSum, homflySpread_twoStrand_three]
  have hmfw := homflySpread_add_two_le_two_mul_braidIndex ℚ grannyKnot
  rw [hsp] at hmfw; omega

/-- The square knot braid `squareKnot` has exact braid index `3`. -/
@[simp] theorem braidIndex_squareKnot : braidIndex squareKnot = 3 := by
  have hle := (braidIndex_le_strands squareKnot).trans_eq
    (by rw [strands_def, predStrands_squareKnot])
  have hsp : homflySpread ℚ squareKnot = 4 := by
    rw [squareKnot_def, homflySpread_connectedSum, homflySpread_twoStrand_three,
      ← mirror_twoStrand, homflySpread_mirror, homflySpread_twoStrand_three]
  have hmfw := homflySpread_add_two_le_two_mul_braidIndex ℚ squareKnot
  rw [hsp] at hmfw; omega

/-- The Borromean rings braid `borromeanBraid` has exact braid index `3`. -/
@[simp] theorem braidIndex_borromeanBraid : braidIndex borromeanBraid = 3 := by
  have hle := (braidIndex_le_strands borromeanBraid).trans_eq
    (by rw [strands_def, predStrands_borromeanBraid])
  have hge : 3 ≤ braidIndex borromeanBraid := by
    simpa [componentCount_borromeanBraid] using componentCount_le_braidIndex borromeanBraid
  omega

/-- Every iterated right-handed trefoil braid `iteratedTrefoil r` presents a knot. -/
theorem isKnot_iteratedTrefoil : ∀ r : ℕ, (iteratedTrefoil r).IsKnot
  | 0 => isKnot_unknot
  | r + 1 => by
    rw [iteratedTrefoil_succ, isKnot_connectedSum_iff]
    exact ⟨isKnot_iteratedTrefoil r, (isKnot_twoStrand_iff 3).mpr ⟨1, by omega⟩⟩

/-- For every field `K` and `r : ℕ`, `homflySpread K (iteratedTrefoil r) = 2 * r`. -/
@[simp] theorem homflySpread_iteratedTrefoil (K : Type*) [Field K] :
    ∀ r : ℕ, homflySpread K (iteratedTrefoil r) = 2 * r
  | 0 => by simp
  | r + 1 => by
    rw [iteratedTrefoil_succ, homflySpread_connectedSum, homflySpread_iteratedTrefoil K r,
      homflySpread_twoStrand_three]; omega

/-- For every `r : ℕ`, `iteratedTrefoil r` has exact braid index `r + 1`. -/
@[simp] theorem braidIndex_iteratedTrefoil (r : ℕ) : braidIndex (iteratedTrefoil r) = r + 1 := by
  have hle := (braidIndex_le_strands (iteratedTrefoil r)).trans_eq (strands_iteratedTrefoil r)
  have hmfw := homflySpread_add_two_le_two_mul_braidIndex ℚ (iteratedTrefoil r)
  rw [homflySpread_iteratedTrefoil] at hmfw; omega

/-- **Surjectivity of the braid index on knots**: for every integer `m ≥ 1`, there exists a knot
presentation `β : MarkovBraid` with `β.IsKnot` and `braidIndex β = m`. -/
theorem exists_isKnot_braidIndex_eq {m : ℕ} (hm : 1 ≤ m) :
    ∃ β : MarkovBraid, β.IsKnot ∧ braidIndex β = m :=
  ⟨iteratedTrefoil (m - 1), isKnot_iteratedTrefoil (m - 1),
    (braidIndex_iteratedTrefoil (m - 1)).trans (Nat.sub_add_cancel hm)⟩

end ClassicalBraidIndices

end MarkovBraid

end PaperLib
