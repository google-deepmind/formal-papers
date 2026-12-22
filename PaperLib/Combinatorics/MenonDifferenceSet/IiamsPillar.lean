module

public import PaperLib.Combinatorics.MenonDifferenceSet.Defs
public import PaperLib.Combinatorics.MenonDifferenceSet.Drad
public import PaperLib.Combinatorics.MenonDifferenceSet.IiamsModels

import PaperLib.Combinatorics.MenonDifferenceSet.CyclicFourExcluded
import PaperLib.Combinatorics.MenonDifferenceSet.ElementaryExcluded
import PaperLib.Combinatorics.MenonDifferenceSet.ExcludedFamilies
import PaperLib.Combinatorics.MenonDifferenceSet.GroupClassification

/-!
# The McFarland–Iiams Classification of Menon Difference Set Groups of Order $4p^2$

This module proves the McFarland–Iiams classification of finite groups of order $4p^2$
($p \ge 5$ prime) admitting Menon difference sets completely under standard Lean axioms, together
with its structural and abelian-nonexistence corollaries, the DRAD-to-Menon bridge, unconditional
generator-order obstructions, non-commutativity proofs, and hypothesis-sharpness counterexamples
at $p = 3$ and $p = 5$:

1. **DRAD-to-Menon bridge, generator orders, non-commutativity, and sharpness witnesses**:
   - `Finset.IsDradDifferenceSet.exists_pos_menon_params` and
     `Finset.IsDradDifferenceSet.isMenonDifferenceSet`: every `(v, k, l)`-DRAD difference set has
     Menon parameters `(4n^2, 2n^2 - n, n^2 - n)` with `|H| = 2n` (`n > 0`) and is therefore a
     Menon difference set.
   - `PresentedGroup.IiamsG4.orderOf_z_eq_four`, `PresentedGroup.IiamsG11.orderOf_z_eq_four`,
     `PresentedGroup.IiamsG13.orderOf_z_eq_four`, `PresentedGroup.IiamsG14.orderOf_z_eq_four`,
     `PresentedGroup.IiamsG15.orderOf_z_eq_four`, `PresentedGroup.IiamsG16.orderOf_z_eq_four`:
     unconditional proof that $\mathrm{ord}(z) = 4$ for all $p, f \in \mathbb{N}$ via the canonical
     quotient homomorphism onto `Multiplicative (ZMod 4)`, together with the isomorphism
     obstructions `PresentedGroup.not_nonempty_mulEquiv_iiams_of_forall_orderOf_ne_four` and
     `PresentedGroup.not_nonempty_mulEquiv_iiams_of_pow_eq_one`.
   - `PresentedGroup.IiamsG4.exists_mul_ne`, `PresentedGroup.IiamsG11.exists_mul_ne`,
     `PresentedGroup.IiamsG13.exists_mul_ne`, `PresentedGroup.IiamsG14.exists_mul_ne`,
     `PresentedGroup.IiamsG15.exists_mul_ne`, `PresentedGroup.IiamsG16.exists_mul_ne`: explicit
     non-commutativity of all six Iiams group families for every odd prime $p$.
   - `Finset.menon36MulSet_sharpness_prime_three` and
     `Finset.singleton_sharpness_non_menon_prime_five`: sharpness counterexamples demonstrating
     that the classification fails at $p = 3$ (`G₃₆ = (ℤ/2ℤ)² × (ℤ/3ℤ)²` with McFarland's
     `(36, 15, 6)` Menon difference set) and fails at $p = 5$ if the Menon parameter hypothesis is
     weakened to `Finset.IsMulDifferenceSet` (`G₁₀₀ = (ℤ/25ℤ) × (ℤ/2ℤ)²` with the singleton
     `(100, 1, 0)`-difference set).
2. **Main theorem (`Finset.IsMenonDifferenceSet.iiams_classification_four_mul_prime_sq`)**:
   for every prime $p \ge 5$ and finite group $G$ of order $4p^2$ containing a Menon difference
   set, either $p \equiv 1 \pmod 4$ and $G \simeq^* G_{11}(p)$, or $G$ is isomorphic to one of
   $G_4(p, f)$ ($(f^2 + 1) \bmod p^2 = 0$), $G_{13}(p)$, or $G_{14}(p, f), G_{15}(p, f),
   G_{16}(p, f)$ ($(f^2 + 1) \bmod p = 0$). Proved unconditionally by combining the $16$-family
   group classification of order $4p^2$ (`GroupClassification`) with the nonexistence proofs for
   $G_1, G_2, G_3, G_5$ (`ExcludedFamilies`), $G_6, G_7, G_8, G_9$ and $G_{11}$ at
   $p \equiv 3 \pmod 4$ (`ElementaryExcluded`), and $G_{10}, G_{12}$ (`CyclicFourExcluded`).
3. **Corollaries**:
   - `Finset.IsMulDifferenceSet.iiams_classification_four_mul_prime_sq_sub` and
     `Finset.IsMulDifferenceSet.iiams_classification_four_mul_prime_sq_add`: direct specializations
     to `(4p^2, 2p^2 - p, p^2 - p)`- and `(4p^2, 2p^2 + p, p^2 + p)`-difference sets.
   - `Finset.IsMenonDifferenceSet.nonempty_mulEquiv_iiamsG13_of_mod_four_eq_three`: when $p \ge 5$
     is prime and $p \equiv 3 \pmod 4$, every group of order $4p^2$ admitting a Menon difference
     set is isomorphic to $G_{13}(p)$.
   - `Finset.IsMenonDifferenceSet.exists_mul_ne_of_four_mul_prime_sq`,
     `Finset.IsMenonDifferenceSet.not_exists_of_commGroup_four_mul_prime_sq`, and
     `Finset.IsAddMenonDifferenceSet.not_exists_of_addCommGroup_four_mul_prime_sq`: McFarland's
     abelian nonexistence theorem for groups of order $4p^2$ ($p \ge 5$ prime).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Finset.IsDradDifferenceSet.exists_pos_menon_params`
- `Finset.IsDradDifferenceSet.isMenonDifferenceSet`
- `PresentedGroup.IiamsG4.orderOf_z_eq_four`, `PresentedGroup.IiamsG11.orderOf_z_eq_four`,
  `PresentedGroup.IiamsG13.orderOf_z_eq_four`, `PresentedGroup.IiamsG14.orderOf_z_eq_four`,
  `PresentedGroup.IiamsG15.orderOf_z_eq_four`, `PresentedGroup.IiamsG16.orderOf_z_eq_four`
- `PresentedGroup.not_nonempty_mulEquiv_iiams_of_forall_orderOf_ne_four`,
  `PresentedGroup.not_nonempty_mulEquiv_iiams_of_pow_eq_one`
- `PresentedGroup.IiamsG4.exists_mul_ne`, `PresentedGroup.IiamsG11.exists_mul_ne`,
  `PresentedGroup.IiamsG13.exists_mul_ne`, `PresentedGroup.IiamsG14.exists_mul_ne`,
  `PresentedGroup.IiamsG15.exists_mul_ne`, `PresentedGroup.IiamsG16.exists_mul_ne`
- `Finset.menon36MulSet_sharpness_prime_three`,
  `Finset.singleton_sharpness_non_menon_prime_five`
- `Finset.IsMenonDifferenceSet.iiams_classification_four_mul_prime_sq`
- `Finset.IsMulDifferenceSet.iiams_classification_four_mul_prime_sq_sub`,
  `Finset.IsMulDifferenceSet.iiams_classification_four_mul_prime_sq_add`
- `Finset.IsMenonDifferenceSet.nonempty_mulEquiv_iiamsG13_of_mod_four_eq_three`
- `Finset.IsMenonDifferenceSet.exists_mul_ne_of_four_mul_prime_sq`,
  `Finset.IsMenonDifferenceSet.not_exists_of_commGroup_four_mul_prime_sq`,
  `Finset.IsAddMenonDifferenceSet.not_exists_of_addCommGroup_four_mul_prime_sq`

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

/-! ### 1. DRAD-to-Menon bridge, generator orders, non-commutativity, and sharpness -/

section DradMenonBridge

namespace Finset

/-- Every `(v, k, l)`-DRAD difference set relative to `H` satisfies `Nat.card H = 2 * n`,
`v = 4 * n ^ 2`, `k = 2 * n ^ 2 - n`, and `l = n ^ 2 - n` for a positive integer `n`. -/
theorem IsDradDifferenceSet.exists_pos_menon_params {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {v k l : ℕ} {H : Subgroup G} {D : Finset G}
    (hD : D.IsDradDifferenceSet v k l H) :
    ∃ n : ℕ, 0 < n ∧ Nat.card H = 2 * n ∧
      v = 4 * n ^ 2 ∧ k = 2 * n ^ 2 - n ∧ l = n ^ 2 - n := by
  rcases hD.even_card_subgroup with ⟨n, hn_add⟩
  have hH : Nat.card H = 2 * n := by omega
  have hn : 0 < n := by
    have := hD.two_le_card_subgroup
    omega
  have hn_sq : n ≤ n ^ 2 := by nlinarith
  have hv : v = 4 * n ^ 2 := by
    rw [hD.card_group_eq_sq, hH]
    ring
  have hk : k = 2 * n ^ 2 - n := by
    have h2k := hD.two_mul_card_eq
    rw [hH] at h2k
    have hmul : 2 * n * (2 * n - 1) = 2 * (2 * n ^ 2 - n) := by
      zify [hn, show 1 ≤ 2 * n by omega, show n ≤ 2 * n ^ 2 by omega]
      ring
    omega
  have hl : l = n ^ 2 - n := by
    have h4l := hD.four_mul_mulDiff_eq
    rw [hH] at h4l
    have hmul : 2 * n * (2 * n - 2) = 4 * (n ^ 2 - n) := by
      zify [hn, show 2 ≤ 2 * n by omega, hn_sq]
      ring
    omega
  exact ⟨n, hn, hH, hv, hk, hl⟩

/-- **Hoagland–Humphries–Nicholson–Poulsen Menon bridge**: every `(v, k, l)`-DRAD difference set
is a Menon difference set on the `(4n^2, 2n^2 - n, n^2 - n)` parameter branch. -/
theorem IsDradDifferenceSet.isMenonDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {H : Subgroup G} {D : Finset G} (hD : D.IsDradDifferenceSet v k l H) :
    D.IsMenonDifferenceSet := by
  rcases hD.exists_pos_menon_params with ⟨n, _, _, rfl, rfl, rfl⟩
  exact isMenonDifferenceSet_of_sub hD.isMulDifferenceSet

end Finset

end DradMenonBridge

section UnconditionalOrderFourAndNoncomm

namespace PresentedGroup

open PaperLib.GroupTheory PaperLib.Combinatorics.MenonDifferenceSet

private lemma ofAdd_one_zmod_four_pow_four :
    (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
  rw [← ofAdd_nsmul, nsmul_one]
  rfl

private lemma orderOf_ofAdd_one_zmod_four :
    orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime ofAdd_one_zmod_four_pow_four fun q hq hdvd ↦ ?_
  have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases q <;> first | decide | exact absurd hq (by decide)

private lemma orderOf_eq_four_of_hom_zmod_four {H : Type*} [Group H] {g : H} (hg : g ^ 4 = 1)
    (φ : H →* Multiplicative (ZMod 4)) (hφ : φ g = Multiplicative.ofAdd 1) :
    orderOf g = 4 := by
  have hdvd1 : orderOf g ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hg
  have hdvd2 : 4 ∣ orderOf g := by
    have hpow : (Multiplicative.ofAdd (1 : ZMod 4)) ^ orderOf g = 1 := by
      rw [← hφ, ← map_pow, pow_orderOf_eq_one, map_one]
    exact orderOf_ofAdd_one_zmod_four ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Unconditional order `orderOf (IiamsG4.z p f) = 4` for all `p, f : ℕ` (requiring no arithmetic
hypotheses on `p` or `f`), proved via the canonical quotient onto `Multiplicative (ZMod 4)`. -/
theorem IiamsG4.orderOf_z_eq_four (p f : ℕ) : orderOf (IiamsG4.z p f) = 4 :=
  orderOf_eq_four_of_hom_zmod_four (IiamsG4.z_pow_four p f)
    (IiamsG4.lift 1 (Multiplicative.ofAdd 1) (one_pow _) ofAdd_one_zmod_four_pow_four (by simp))
    (IiamsG4.lift_z _ _ _ _ _)

/-- Unconditional order `orderOf (IiamsG11.z p) = 4` for all `p : ℕ`. -/
theorem IiamsG11.orderOf_z_eq_four (p : ℕ) : orderOf (IiamsG11.z p) = 4 :=
  orderOf_eq_four_of_hom_zmod_four (IiamsG11.z_pow_four p)
    (IiamsG11.lift 1 1 (Multiplicative.ofAdd 1) (one_pow _) (one_pow _) rfl
      ofAdd_one_zmod_four_pow_four (by simp) (by simp))
    (IiamsG11.lift_z _ _ _ _ _ _ _ _ _)

/-- Unconditional order `orderOf (IiamsG13.z p) = 4` for all `p : ℕ`. -/
theorem IiamsG13.orderOf_z_eq_four (p : ℕ) : orderOf (IiamsG13.z p) = 4 :=
  orderOf_eq_four_of_hom_zmod_four (IiamsG13.z_pow_four p)
    (IiamsG13.lift 1 1 (Multiplicative.ofAdd 1) (one_pow _) (one_pow _) rfl
      ofAdd_one_zmod_four_pow_four (by simp) (by simp))
    (IiamsG13.lift_z _ _ _ _ _ _ _ _ _)

/-- Unconditional order `orderOf (IiamsG14.z p f) = 4` for all `p, f : ℕ`. -/
theorem IiamsG14.orderOf_z_eq_four (p f : ℕ) : orderOf (IiamsG14.z p f) = 4 :=
  orderOf_eq_four_of_hom_zmod_four (IiamsG14.z_pow_four p f)
    (IiamsG14.lift 1 1 (Multiplicative.ofAdd 1) (one_pow _) (one_pow _) rfl
      ofAdd_one_zmod_four_pow_four (by simp) (by simp))
    (IiamsG14.lift_z _ _ _ _ _ _ _ _ _)

/-- Unconditional order `orderOf (IiamsG15.z p f) = 4` for all `p, f : ℕ`. -/
theorem IiamsG15.orderOf_z_eq_four (p f : ℕ) : orderOf (IiamsG15.z p f) = 4 :=
  orderOf_eq_four_of_hom_zmod_four (IiamsG15.z_pow_four p f)
    (IiamsG15.lift 1 1 (Multiplicative.ofAdd 1) (one_pow _) (one_pow _) rfl
      ofAdd_one_zmod_four_pow_four (by simp) (by simp))
    (IiamsG15.lift_z _ _ _ _ _ _ _ _ _)

/-- Unconditional order `orderOf (IiamsG16.z p f) = 4` for all `p, f : ℕ`. -/
theorem IiamsG16.orderOf_z_eq_four (p f : ℕ) : orderOf (IiamsG16.z p f) = 4 :=
  orderOf_eq_four_of_hom_zmod_four (IiamsG16.z_pow_four p f)
    (IiamsG16.lift 1 1 (Multiplicative.ofAdd 1) (one_pow _) (one_pow _) rfl
      ofAdd_one_zmod_four_pow_four (by simp) (by simp))
    (IiamsG16.lift_z _ _ _ _ _ _ _ _ _)

private lemma not_nonempty_mulEquiv_of_orderOf_eq_four {G : Type u} [Group G]
    (hG : ∀ g : G, orderOf g ≠ 4) {H : Type*} [Group H] {z : H} (hz : orderOf z = 4) :
    ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  exact hG (e.symm z) ((e.symm.orderOf_eq z).trans hz)

/-- If no element of `G` has order `4`, then for all `p, f : ℕ`, `G` is not isomorphic to any of
the six presented groups `IiamsG4 p f`, `IiamsG11 p`, `IiamsG13 p`, `IiamsG14 p f`,
`IiamsG15 p f`, or `IiamsG16 p f`. -/
theorem not_nonempty_mulEquiv_iiams_of_forall_orderOf_ne_four {G : Type u} [Group G]
    (hG : ∀ g : G, orderOf g ≠ 4) (p f : ℕ) :
    ¬ Nonempty (G ≃* IiamsG4 p f) ∧
      ¬ Nonempty (G ≃* IiamsG11 p) ∧
      ¬ Nonempty (G ≃* IiamsG13 p) ∧
      ¬ Nonempty (G ≃* IiamsG14 p f) ∧
      ¬ Nonempty (G ≃* IiamsG15 p f) ∧
      ¬ Nonempty (G ≃* IiamsG16 p f) :=
  ⟨not_nonempty_mulEquiv_of_orderOf_eq_four hG (IiamsG4.orderOf_z_eq_four p f),
   not_nonempty_mulEquiv_of_orderOf_eq_four hG (IiamsG11.orderOf_z_eq_four p),
   not_nonempty_mulEquiv_of_orderOf_eq_four hG (IiamsG13.orderOf_z_eq_four p),
   not_nonempty_mulEquiv_of_orderOf_eq_four hG (IiamsG14.orderOf_z_eq_four p f),
   not_nonempty_mulEquiv_of_orderOf_eq_four hG (IiamsG15.orderOf_z_eq_four p f),
   not_nonempty_mulEquiv_of_orderOf_eq_four hG (IiamsG16.orderOf_z_eq_four p f)⟩

/-- If `¬ 4 ∣ m` and every element of `G` satisfies `g ^ m = 1`, then for all `p, f : ℕ`, `G` is
not isomorphic to any of `IiamsG4 p f`, `IiamsG11 p`, `IiamsG13 p`, `IiamsG14 p f`,
`IiamsG15 p f`, or `IiamsG16 p f`. -/
theorem not_nonempty_mulEquiv_iiams_of_pow_eq_one {G : Type u} [Group G] {m : ℕ}
    (hm : ¬ 4 ∣ m) (hpow : ∀ g : G, g ^ m = 1) (p f : ℕ) :
    ¬ Nonempty (G ≃* IiamsG4 p f) ∧
      ¬ Nonempty (G ≃* IiamsG11 p) ∧
      ¬ Nonempty (G ≃* IiamsG13 p) ∧
      ¬ Nonempty (G ≃* IiamsG14 p f) ∧
      ¬ Nonempty (G ≃* IiamsG15 p f) ∧
      ¬ Nonempty (G ≃* IiamsG16 p f) := by
  refine not_nonempty_mulEquiv_iiams_of_forall_orderOf_ne_four (fun g h4 ↦ hm ?_) p f
  exact h4 ▸ orderOf_dvd_iff_pow_eq_one.mpr (hpow g)

private lemma exists_mul_ne_of_semidirect {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a) {a : A} (ha : α a ≠ a)
    {H : Type*} [Group H]
    (e : H ≃* Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4)) :
    ∃ x y : H, x * y ≠ y * x := by
  let g₁ : Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4) :=
    SemidirectProduct.inl (Multiplicative.ofAdd a)
  let g₂ : Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4) :=
    SemidirectProduct.inr (Multiplicative.ofAdd 1)
  refine ⟨e.symm g₁, e.symm g₂, fun hcomm ↦ ha ?_⟩
  have hcommS : g₁ * g₂ = g₂ * g₁ := by
    have hmap := congrArg e hcomm
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hmap
  have hconj : g₂⁻¹ * g₁ * g₂ = g₁ := by
    rw [mul_assoc, hcommS, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one] at hconj
  exact Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective hconj)

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  rcases hp.eq_two_or_odd with rfl | _
  · exact absurd hodd (by decide)
  · have := hp.two_le
    omega

private lemma neg_one_ne_one_zmod {m : ℕ} (hm : 3 ≤ m) : (-1 : ZMod m) ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    calc
      ((2 : ℕ) : ZMod m) = 1 + 1 := by norm_num
      _ = -1 + 1 := by nth_rw 1 [← h]
      _ = 0 := neg_add_cancel 1
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private lemma natCast_ne_one_of_sq_add_one_mod {m f : ℕ} (hm : 3 ≤ m)
    (hf : (f ^ 2 + 1) % m = 0) : (f : ZMod m) ≠ 1 := by
  intro h1
  have hsq := zmod_sq_eq_neg_one hf
  rw [h1, one_pow] at hsq
  exact neg_one_ne_one_zmod hm hsq.symm

private lemma one_ne_zero_zmod {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [(ZMod.val_eq_one (by omega) 1).mpr rfl, ZMod.val_zero] at hval
  omega

/-- For every odd prime `p` and `f` with `(f ^ 2 + 1) % (p ^ 2) = 0`, `IiamsG4 p f` is
non-abelian. -/
theorem IiamsG4.exists_mul_ne {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    ∃ u v : IiamsG4 p f, u * v ≠ v * u := by
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  refine exists_mul_ne_of_semidirect (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf)
    (a := (1 : ZMod (p ^ 2))) ?_ (iiamsG4MulEquiv hp hf)
  rw [iiamsG4Aut_apply, mul_one]
  exact natCast_ne_one_of_sq_add_one_mod (by nlinarith) hf

/-- For every odd prime `p`, `IiamsG11 p` is non-abelian. -/
theorem IiamsG11.exists_mul_ne {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ u v : IiamsG11 p, u * v ≠ v * u := by
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  refine exists_mul_ne_of_semidirect (iiamsG11Aut p) (iiamsG11Aut_iter_four p)
    (a := ((0, 1) : ZMod p × ZMod p)) ?_ (iiamsG11MulEquiv hp)
  intro h
  exact neg_one_ne_one_zmod hp3 (congrArg Prod.snd h)

/-- For every prime `p`, `IiamsG13 p` is non-abelian. -/
theorem IiamsG13.exists_mul_ne {p : ℕ} (hp : p.Prime) :
    ∃ u v : IiamsG13 p, u * v ≠ v * u := by
  refine exists_mul_ne_of_semidirect (iiamsG13Aut p) (iiamsG13Aut_iter_four p)
    (a := ((1, 0) : ZMod p × ZMod p)) ?_ (iiamsG13MulEquiv hp)
  intro h
  exact one_ne_zero_zmod hp.two_le (congrArg Prod.fst h).symm

/-- For every odd prime `p` and `f` with `(f ^ 2 + 1) % p = 0`, `IiamsG14 p f` is non-abelian. -/
theorem IiamsG14.exists_mul_ne {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    ∃ u v : IiamsG14 p f, u * v ≠ v * u := by
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  refine exists_mul_ne_of_semidirect (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf)
    (a := ((0, 1) : ZMod p × ZMod p)) ?_ (iiamsG14MulEquiv hp hf)
  intro h
  have hsnd := congrArg Prod.snd h
  simp only [iiamsG14Aut_apply, mul_one] at hsnd
  exact natCast_ne_one_of_sq_add_one_mod hp3 hf hsnd

/-- For every odd prime `p` and `f` with `(f ^ 2 + 1) % p = 0`, `IiamsG15 p f` is non-abelian. -/
theorem IiamsG15.exists_mul_ne {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    ∃ u v : IiamsG15 p f, u * v ≠ v * u := by
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  refine exists_mul_ne_of_semidirect (iiamsG15Aut p f hf) (iiamsG15Aut_iter_four p f hf)
    (a := ((1, 0) : ZMod p × ZMod p)) ?_ (iiamsG15MulEquiv hp hf)
  intro h
  exact neg_one_ne_one_zmod hp3 (congrArg Prod.fst h)

/-- For every odd prime `p` and `f` with `(f ^ 2 + 1) % p = 0`, `IiamsG16 p f` is non-abelian. -/
theorem IiamsG16.exists_mul_ne {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    ∃ u v : IiamsG16 p f, u * v ≠ v * u := by
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  refine exists_mul_ne_of_semidirect (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)
    (a := ((1, 0) : ZMod p × ZMod p)) ?_ (iiamsG16MulEquiv hp hf)
  intro h
  have hfst := congrArg Prod.fst h
  simp only [iiamsG16Aut_apply, mul_one] at hfst
  exact natCast_ne_one_of_sq_add_one_mod hp3 hf hfst

end PresentedGroup

end UnconditionalOrderFourAndNoncomm

section SharpnessWitnesses

open PaperLib.Combinatorics.MenonDifferenceSet

namespace Finset

/-- **Sharpness of `5 ≤ p` in the McFarland–Iiams classification (`p = 3`)**: the finite abelian
group `G₃₆ = Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3))` has order `4 * 3 ^ 2 = 36`
for the odd prime `p = 3` and contains the Menon difference set `Finset.menon36MulSet`, yet every
element satisfies `g ^ 6 = 1` and `G₃₆` is not isomorphic to any of `IiamsG4 3 f`, `IiamsG11 3`,
`IiamsG13 3`, `IiamsG14 3 f`, `IiamsG15 3 f`, or `IiamsG16 3 f` for any `f : ℕ`. -/
theorem menon36MulSet_sharpness_prime_three :
    Nat.Prime 3 ∧ Odd 3 ∧
      Fintype.card (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3))) = 4 * 3 ^ 2 ∧
      menon36MulSet.IsMenonDifferenceSet ∧
      (∀ g : Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)), g ^ 6 = 1) ∧
      (∀ f : ℕ,
        ¬ Nonempty (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) ≃*
            IiamsG4 3 f) ∧
          ¬ Nonempty (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) ≃*
            IiamsG11 3) ∧
          ¬ Nonempty (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) ≃*
            IiamsG13 3) ∧
          ¬ Nonempty (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) ≃*
            IiamsG14 3 f) ∧
          ¬ Nonempty (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) ≃*
            IiamsG15 3 f) ∧
          ¬ Nonempty (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) ≃*
            IiamsG16 3 f)) := by
  have hcard : Fintype.card (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3))) =
      4 * 3 ^ 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd]
    simp [Fintype.card_prod, ZMod.card]
  have hpow6 : ∀ g : Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)), g ^ 6 = 1 := by
    intro g
    induction g using Multiplicative.rec with
    | ofAdd x =>
      rw [← ofAdd_nsmul]
      have hx : 6 • x = 0 := by
        rcases x with ⟨⟨u₁, u₂⟩, ⟨w₁, w₂⟩⟩
        have h62 : (6 : ZMod 2) = 0 := by decide
        have h63 : (6 : ZMod 3) = 0 := by decide
        ext <;> simp [nsmul_eq_mul, h62, h63]
      rw [hx, ofAdd_zero]
  refine ⟨by decide, by decide, hcard, isMenonDifferenceSet_menon36MulSet, hpow6, fun f ↦ ?_⟩
  exact PresentedGroup.not_nonempty_mulEquiv_iiams_of_pow_eq_one (by decide) hpow6 3 f

/-- **Sharpness of the Menon parameter condition (`p = 5`)**: the finite abelian group
`G₁₀₀ = Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2))` has order `4 * 5 ^ 2 = 100` for the prime
`p = 5 ≥ 5` and admits the `(100, 1, 0)`-difference set `{1}` (which is not a Menon difference
set), yet every element satisfies `g ^ 50 = 1` and `G₁₀₀` is not isomorphic to any of
`IiamsG4 5 f`, `IiamsG11 5`, `IiamsG13 5`, `IiamsG14 5 f`, `IiamsG15 5 f`, or `IiamsG16 5 f` for
any `f : ℕ`. -/
theorem singleton_sharpness_non_menon_prime_five :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧
      Fintype.card (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2))) = 4 * 5 ^ 2 ∧
      ({1} : Finset (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)))).IsMulDifferenceSet 100 1 0 ∧
      ¬ ({1} : Finset (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)))).IsMenonDifferenceSet ∧
      (∀ g : Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)), g ^ 50 = 1) ∧
      (∀ f : ℕ,
        ¬ Nonempty (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)) ≃*
            IiamsG4 5 f) ∧
          ¬ Nonempty (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)) ≃*
            IiamsG11 5) ∧
          ¬ Nonempty (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)) ≃*
            IiamsG13 5) ∧
          ¬ Nonempty (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)) ≃*
            IiamsG14 5 f) ∧
          ¬ Nonempty (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)) ≃*
            IiamsG15 5 f) ∧
          ¬ Nonempty (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)) ≃*
            IiamsG16 5 f)) := by
  have hcard : Fintype.card (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2))) = 4 * 5 ^ 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd]
    simp [Fintype.card_prod, ZMod.card]
  have hcard100 : Fintype.card (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2))) = 100 := by
    omega
  have hds :
      ({1} : Finset (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)))).IsMulDifferenceSet 100 1 0 :=
    hcard100 ▸ isMulDifferenceSet_singleton 1
  have hnot_menon :
      ¬ ({1} : Finset (Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)))).IsMenonDifferenceSet := by
    rw [isMenonDifferenceSet_iff_of_card_eq hcard]
    rintro (h | h) <;>
      · have hc := h.card
        rw [card_singleton] at hc
        omega
  have hpow50 : ∀ g : Multiplicative (ZMod 25 × (ZMod 2 × ZMod 2)), g ^ 50 = 1 := by
    intro g
    induction g using Multiplicative.rec with
    | ofAdd x =>
      rw [← ofAdd_nsmul]
      have hx : 50 • x = 0 := by
        rcases x with ⟨a, ⟨b₁, b₂⟩⟩
        have h50_25 : (50 : ZMod 25) = 0 := by decide
        have h50_2 : (50 : ZMod 2) = 0 := by decide
        ext <;> simp [nsmul_eq_mul, h50_25, h50_2]
      rw [hx, ofAdd_zero]
  refine ⟨by decide, le_rfl, hcard, hds, hnot_menon, hpow50, fun f ↦ ?_⟩
  exact PresentedGroup.not_nonempty_mulEquiv_iiams_of_pow_eq_one (by decide) hpow50 5 f

end Finset

end SharpnessWitnesses

/-! ### 2. Main theorem: McFarland–Iiams classification of Menon groups of order $4p^2$ -/

section ClassificationTheorem

open PaperLib.Combinatorics.MenonDifferenceSet

namespace Finset

/-- **McFarland–Iiams Classification of Menon Difference Set Groups of Order $4p^2$**
(J. E. Iiams, *On difference sets in groups of order $4p^2$*, J. Combin. Theory Ser. A 75 (1996),
no. 2, 256–276, Theorem 1.1; building on R. L. McFarland, *Difference sets in abelian groups of
order $4p^2$*, Mitt. Math. Sem. Giessen No. 192 (1989), 1–70):
for every prime `p ≥ 5` and every finite group `G` of order `4 * p ^ 2` containing a Menon
difference set `D`, either:
- `p % 4 = 1` and `G` is isomorphic to `IiamsG11 p`; or
- `G` is isomorphic to `IiamsG4 p f` for some `f : ℕ` with `(f ^ 2 + 1) % (p ^ 2) = 0`,
  `IiamsG13 p`, or one of `IiamsG14 p f`, `IiamsG15 p f`, `IiamsG16 p f` for some `f : ℕ` with
  `(f ^ 2 + 1) % p = 0`. -/
theorem IsMenonDifferenceSet.iiams_classification_four_mul_prime_sq
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2)
    {D : Finset G} (hD : D.IsMenonDifferenceSet) :
    (p % 4 = 1 ∧ Nonempty (G ≃* IiamsG11 p)) ∨
      ((∃ f : ℕ, (f ^ 2 + 1) % (p ^ 2) = 0 ∧ Nonempty (G ≃* IiamsG4 p f)) ∨
        Nonempty (G ≃* IiamsG13 p) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG14 p f)) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG15 p f)) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG16 p f))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpush : ∀ {H : Type} [Group H] [Fintype H] [DecidableEq H],
      Nonempty (G ≃* H) → ∃ E : Finset H, E.IsMenonDifferenceSet := fun ⟨e⟩ ↦
    ⟨D.map e.toEmbedding, e.isMenonDifferenceSet_map_iff.mpr hD⟩
  rcases PresentedGroup.classify_group_four_mul_prime_sq hp hp5 hcard with
    h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · exact absurd (hpush h1) (not_exists_isMenonDifferenceSet_iiamsG1 hp hp5)
  · exact absurd (hpush h2) (not_exists_isMenonDifferenceSet_iiamsG2 hp hp5)
  · exact absurd (hpush h3) (not_exists_isMenonDifferenceSet_iiamsG3 hp hp5)
  · exact Or.inr (Or.inl h4)
  · exact absurd (hpush h5) (not_exists_isMenonDifferenceSet_iiamsG5 hp hp5)
  · exact absurd (hpush h6) (not_exists_isMenonDifferenceSet_iiamsG6 hp hp5)
  · exact absurd (hpush h7) (not_exists_isMenonDifferenceSet_iiamsG7 hp hp5)
  · exact absurd (hpush h8) (not_exists_isMenonDifferenceSet_iiamsG8 hp hp5)
  · exact absurd (hpush h9) (not_exists_isMenonDifferenceSet_iiamsG9 hp hp5)
  · exact absurd (hpush h10) (not_exists_isMenonDifferenceSet_iiamsG10 hp hp5)
  · rcases h11 with ⟨e⟩
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.odd_of_ne_two (by omega) with ⟨k, rfl⟩; omega
    rcases hmod with hp1 | hp3
    · exact Or.inl ⟨hp1, ⟨e⟩⟩
    · exact absurd ⟨D, hD⟩
        (not_exists_isMenonDifferenceSet_iiamsG11_of_mod_four_eq_three hp hp5 hp3 e)
  · exact absurd (hpush h12) (not_exists_isMenonDifferenceSet_iiamsG12 hp hp5)
  · exact Or.inr (Or.inr (Or.inl h13))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h14)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h16))))

end Finset

end ClassificationTheorem

/-! ### 3. Corollaries -/

section Corollaries

open PaperLib.Combinatorics.MenonDifferenceSet

private lemma not_sq_add_one_mod_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (f : ℕ) : (f ^ 2 + 1) % p ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hf
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (PaperLib.GroupTheory.zmod_sq_eq_neg_one hf) hp3

private lemma not_sq_add_one_mod_sq_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (f : ℕ) : (f ^ 2 + 1) % (p ^ 2) ≠ 0 := by
  intro hf
  have hdvd : p ∣ f ^ 2 + 1 :=
    dvd_trans (dvd_pow_self p (by decide)) (Nat.dvd_of_mod_eq_zero hf)
  exact not_sq_add_one_mod_eq_zero_of_mod_four_eq_three hp hp3 f (Nat.mod_eq_zero_of_dvd hdvd)

private lemma exists_mul_ne_of_nonempty_mulEquiv {G : Type u} [Group G] {H : Type*} [Group H]
    (he : Nonempty (G ≃* H)) (hH : ∃ u v : H, u * v ≠ v * u) : ∃ x y : G, x * y ≠ y * x := by
  rcases he with ⟨e⟩
  rcases hH with ⟨u, v, huv⟩
  refine ⟨e.symm u, e.symm v, fun hcomm ↦ huv ?_⟩
  have hmap := congrArg e hcomm
  simpa only [map_mul, MulEquiv.apply_symm_apply] using hmap

namespace Finset

/-- Specialization of the McFarland–Iiams classification to `(4p^2, 2p^2 - p, p^2 - p)`-difference
sets for primes `p ≥ 5`. -/
theorem IsMulDifferenceSet.iiams_classification_four_mul_prime_sq_sub
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G}
    (hD : D.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p)) :
    (p % 4 = 1 ∧ Nonempty (G ≃* IiamsG11 p)) ∨
      ((∃ f : ℕ, (f ^ 2 + 1) % (p ^ 2) = 0 ∧ Nonempty (G ≃* IiamsG4 p f)) ∨
        Nonempty (G ≃* IiamsG13 p) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG14 p f)) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG15 p f)) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG16 p f))) :=
  (isMenonDifferenceSet_of_sub hD).iiams_classification_four_mul_prime_sq hp hp5 hD.card_group

/-- Specialization of the McFarland–Iiams classification to `(4p^2, 2p^2 + p, p^2 + p)`-difference
sets for primes `p ≥ 5`. -/
theorem IsMulDifferenceSet.iiams_classification_four_mul_prime_sq_add
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G}
    (hD : D.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 + p) (p ^ 2 + p)) :
    (p % 4 = 1 ∧ Nonempty (G ≃* IiamsG11 p)) ∨
      ((∃ f : ℕ, (f ^ 2 + 1) % (p ^ 2) = 0 ∧ Nonempty (G ≃* IiamsG4 p f)) ∨
        Nonempty (G ≃* IiamsG13 p) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG14 p f)) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG15 p f)) ∨
        (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG16 p f))) :=
  (isMenonDifferenceSet_of_add hD).iiams_classification_four_mul_prime_sq hp hp5 hD.card_group

/-- **Rigidity at `p ≡ 3 (mod 4)`**: for every prime `p ≥ 5` with `p % 4 = 3`, any finite group `G`
of order `4 * p ^ 2` containing a Menon difference set is isomorphic to `IiamsG13 p`. -/
theorem IsMenonDifferenceSet.nonempty_mulEquiv_iiamsG13_of_mod_four_eq_three
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2)
    {D : Finset G} (hD : D.IsMenonDifferenceSet) :
    Nonempty (G ≃* IiamsG13 p) := by
  rcases hD.iiams_classification_four_mul_prime_sq hp hp5 hcard with
    ⟨hp1, _⟩ | ⟨f, hf, _⟩ | h13 | ⟨f, hf, _⟩ | ⟨f, hf, _⟩ | ⟨f, hf, _⟩
  · omega
  · exact absurd hf (not_sq_add_one_mod_sq_eq_zero_of_mod_four_eq_three hp hp3 f)
  · exact h13
  · exact absurd hf (not_sq_add_one_mod_eq_zero_of_mod_four_eq_three hp hp3 f)
  · exact absurd hf (not_sq_add_one_mod_eq_zero_of_mod_four_eq_three hp hp3 f)
  · exact absurd hf (not_sq_add_one_mod_eq_zero_of_mod_four_eq_three hp hp3 f)

/-- Every finite group `G` of order `4 * p ^ 2` (`p ≥ 5` prime) admitting a Menon difference set is
non-abelian. -/
theorem IsMenonDifferenceSet.exists_mul_ne_of_four_mul_prime_sq
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2)
    {D : Finset G} (hD : D.IsMenonDifferenceSet) :
    ∃ x y : G, x * y ≠ y * x := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hD.iiams_classification_four_mul_prime_sq hp hp5 hcard with
    ⟨_, he⟩ | ⟨f, hf, he⟩ | he | ⟨f, hf, he⟩ | ⟨f, hf, he⟩ | ⟨f, hf, he⟩
  · exact exists_mul_ne_of_nonempty_mulEquiv he (PresentedGroup.IiamsG11.exists_mul_ne hp hodd)
  · exact exists_mul_ne_of_nonempty_mulEquiv he (PresentedGroup.IiamsG4.exists_mul_ne hp hodd hf)
  · exact exists_mul_ne_of_nonempty_mulEquiv he (PresentedGroup.IiamsG13.exists_mul_ne hp)
  · exact exists_mul_ne_of_nonempty_mulEquiv he (PresentedGroup.IiamsG14.exists_mul_ne hp hodd hf)
  · exact exists_mul_ne_of_nonempty_mulEquiv he (PresentedGroup.IiamsG15.exists_mul_ne hp hodd hf)
  · exact exists_mul_ne_of_nonempty_mulEquiv he (PresentedGroup.IiamsG16.exists_mul_ne hp hodd hf)

/-- **McFarland's Abelian Nonexistence Theorem** (R. L. McFarland, 1989): for every prime `p ≥ 5`,
no finite commutative group `G` of order `4 * p ^ 2` admits a Menon difference set. -/
theorem IsMenonDifferenceSet.not_exists_of_commGroup_four_mul_prime_sq
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2) :
    ¬ ∃ D : Finset G, D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  rcases hD.exists_mul_ne_of_four_mul_prime_sq hp hp5 hcard with ⟨x, y, hne⟩
  exact hne (mul_comm x y)

/-- Additive form of **McFarland's Abelian Nonexistence Theorem**: for every prime `p ≥ 5`, no
finite additive commutative group `G` of order `4 * p ^ 2` admits an additive Menon difference
set. -/
theorem IsAddMenonDifferenceSet.not_exists_of_addCommGroup_four_mul_prime_sq
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2) :
    ¬ ∃ D : Finset G, D.IsAddMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard_mul : Fintype.card (Multiplicative G) = 4 * p ^ 2 := by
    rwa [Fintype.card_congr Multiplicative.toAdd]
  exact IsMenonDifferenceSet.not_exists_of_commGroup_four_mul_prime_sq hp hp5 hcard_mul
    ⟨D.map Multiplicative.ofAdd.toEmbedding, isMenonDifferenceSet_map_ofAdd_iff.mpr hD⟩

end Finset

end Corollaries
