module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Sylow

/-!
# DCI-Group Classification for Dihedral Groups of Order `2p`

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that for every prime `p`, the dihedral group `DihedralGroup p` of order `2 * p` is a
DCI-group (`DihedralGroup.isDCIGroup_of_prime`) and hence a CI-group
(`DihedralGroup.isCIGroup_of_prime`):

1. **Order `4` (`p = 2`)**: `DihedralGroup.isDCIGroup_two_base` classifies loopless connection
   sets in `DihedralGroup 2` (`D_4 ≃ C_2 × C_2`) by cardinality and transitive `MulAut` action on
   non-identity elements.
2. **Odd prime `p ≥ 3`**: `DihedralGroup.isDCIGroup_of_prime` applies Babai's regular subgroup
   conjugacy criterion (`Group.isDCIGroup_of_forall_conj_in_cayleyAutSubgroup`), conjugating the
   rotation subgroup `⟨r 1⟩` via Sylow `p`-subgroups of `Digraph.cayleyAutSubgroup`, classifying
   the invariant `ZMod p`-subspace of block translations on rotations and reflections, rescaling
   reflections when the full block group preserves adjacency, and identifying the resulting
   conjugate reflection involution with left multiplication by a reflection `sr a`.

## Main declarations

- `DihedralGroup.isDCIGroup_two_base`
- `DihedralGroup.isDCIGroup_of_prime`
- `DihedralGroup.isCIGroup_of_prime`

## References

* Péter P. Pálfy, *On the isomorphism problem of Cayley digraphs*, arXiv:2610.33692 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DihedralGroup

/-! ### 1. Base Case `p = 2` (`D_4`) -/

section DihedralTwoBase

private def d4SwapFun (x y g : DihedralGroup 2) : DihedralGroup 2 :=
  if g = x then y else if g = y then x else g

private lemma d4SwapFun_invol (x y g : DihedralGroup 2) :
    d4SwapFun x y (d4SwapFun x y g) = g := by
  dsimp only [d4SwapFun]
  split_ifs <;> simp_all

private lemma dihedralTwo_mulAut_swap {x y : DihedralGroup 2} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ α : MulAut (DihedralGroup 2), α x = y := by
  have hexh : ∀ g : DihedralGroup 2, g = 1 ∨ g = .r 1 ∨ g = .sr 0 ∨ g = .sr 1 := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hmul : ∀ a b : DihedralGroup 2,
      d4SwapFun x y (a * b) = d4SwapFun x y a * d4SwapFun x y b := by
    rcases hexh x with rfl | rfl | rfl | rfl
    · exact absurd rfl hx
    all_goals
      rcases hexh y with rfl | rfl | rfl | rfl
      · exact absurd rfl hy
      all_goals decide
  refine ⟨⟨⟨d4SwapFun x y, d4SwapFun x y, d4SwapFun_invol x y, d4SwapFun_invol x y⟩, hmul⟩, ?_⟩
  simp [d4SwapFun]

private lemma ncard_eq_of_cayleyIso {G : Type*} [Group G] {S T : Set G}
    (φ : (Digraph.cayley G S).Iso (Digraph.cayley G T)) : S.ncard = T.ncard := by
  classical
  let e : (Digraph.cayley G S).outNeighborSet 1 ≃
      (Digraph.cayley G T).outNeighborSet (φ 1) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, φ.map_rel_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y,
        (φ.map_rel_iff (a := 1) (b := φ.symm y)).mp
          (by rw [RelIso.apply_symm_apply]; exact hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
  rw [← Digraph.ncard_outNeighborSet_cayley S 1, ← Digraph.ncard_outNeighborSet_cayley T (φ 1)]
  simpa [Set.ncard_def] using Nat.card_congr e

private lemma dihedralTwo_subset_classify (U : Set (DihedralGroup 2))
    (h1 : (1 : DihedralGroup 2) ∉ U) :
    (U.ncard = 0 ∧ U = ∅) ∨
    (U.ncard = 1 ∧ ∃ x : DihedralGroup 2, x ≠ 1 ∧ U = {x}) ∨
    (U.ncard = 2 ∧ ∃ x : DihedralGroup 2, x ≠ 1 ∧ U = ({1}ᶜ : Set (DihedralGroup 2)) \ {x}) ∨
    (U.ncard = 3 ∧ U = ({1}ᶜ : Set (DihedralGroup 2))) := by
  classical
  let C : Set (DihedralGroup 2) := {1}ᶜ
  have hsub : U ⊆ C := fun x hx h1x ↦ h1 ((Set.mem_singleton_iff.mp h1x) ▸ hx)
  have hC_card : C.ncard = 3 := by
    have hfin : (Finset.univ.erase (1 : DihedralGroup 2) : Set (DihedralGroup 2)) = C := by
      ext x; simp [C]
    rw [← hfin, Set.ncard_coe_finset]
    decide
  have hle : U.ncard ≤ 3 := hC_card ▸ Set.ncard_le_ncard hsub (Set.toFinite C)
  have hcases : U.ncard = 0 ∨ U.ncard = 1 ∨ U.ncard = 2 ∨ U.ncard = 3 := by omega
  rcases hcases with h0 | h1c | h2 | h3
  · exact Or.inl ⟨h0, (Set.ncard_eq_zero (Set.toFinite U)).mp h0⟩
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1c
    have hx1 : x ≠ 1 := fun h ↦ h1 (by rw [hx, h]; exact Set.mem_singleton 1)
    exact Or.inr (Or.inl ⟨h1c, x, hx1, hx⟩)
  · have hdiff_card : (C \ U).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite C)
      omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hdiff_card
    have hxC : x ∈ C := Set.sdiff_subset (hx ▸ Set.mem_singleton x)
    have hx1 : x ≠ 1 := hxC
    have hUeq : U = C \ {x} := by
      rw [← hx, sdiff_sdiff_eq_self hsub]
    exact Or.inr (Or.inr (Or.inl ⟨h2, x, hx1, hUeq⟩))
  · have hEq : U = C := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)
    exact Or.inr (Or.inr (Or.inr ⟨h3, hEq⟩))

/-- Base case (`p = 2`) under standard Lean axioms: `DihedralGroup 2` (`D_4 ≃ C_2 × C_2`) is a
DCI-group. -/
theorem isDCIGroup_two_base : Group.IsDCIGroup (DihedralGroup 2) := by
  rw [Group.isDCIGroup_iff_loopless]
  intro S T h1S h1T ⟨φ⟩
  have hcard := ncard_eq_of_cayleyIso φ
  rcases dihedralTwo_subset_classify S h1S with
      ⟨hcS, rfl⟩ | ⟨hcS, x, hx1, rfl⟩ | ⟨hcS, x, hx1, rfl⟩ | ⟨hcS, rfl⟩ <;>
    rcases dihedralTwo_subset_classify T h1T with
      ⟨hcT, rfl⟩ | ⟨hcT, y, hy1, rfl⟩ | ⟨hcT, y, hy1, rfl⟩ | ⟨hcT, rfl⟩
  · exact ⟨1, by simp⟩
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · obtain ⟨α, hα⟩ := dihedralTwo_mulAut_swap hx1 hy1
    exact ⟨α, by simp [hα]⟩
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · obtain ⟨α, hα⟩ := dihedralTwo_mulAut_swap hx1 hy1
    refine ⟨α, ?_⟩
    have hCimg : α '' ({1}ᶜ : Set (DihedralGroup 2)) = {1}ᶜ := by
      ext z
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨w, hw, hwz⟩ h1z ↦
          hw (α.injective (hwz.trans (h1z.trans (map_one α).symm))),
        fun hz ↦ ⟨α.symm z, fun h ↦ hz (by simpa using congrArg α h),
          α.apply_symm_apply z⟩⟩
    rw [Set.image_sdiff α.injective, hCimg, Set.image_singleton, hα]
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact ⟨1, by simp⟩

end DihedralTwoBase

/-! ### 2. Odd Prime Case `p ≥ 3` via Babai's Regular Subgroup Conjugacy Criterion -/

section DihedralOddPrime

open scoped Nat

private def parityTag {p : ℕ} : DihedralGroup p → Bool
  | .r _ => false
  | .sr _ => true

private def blockPerm (p : ℕ) (c : ZMod p × ZMod p) : Equiv.Perm (DihedralGroup p) where
  toFun
    | .r i => .r (i + c.1)
    | .sr i => .sr (i + c.2)
  invFun
    | .r i => .r (i - c.1)
    | .sr i => .sr (i - c.2)
  left_inv
    | .r i => by simp
    | .sr i => by simp
  right_inv
    | .r i => by simp
    | .sr i => by simp

private def blockHom (p : ℕ) :
    Multiplicative (ZMod p × ZMod p) →* Equiv.Perm (DihedralGroup p) where
  toFun c := blockPerm p (Multiplicative.toAdd c)
  map_one' := by
    ext g
    rcases g with i | i <;> simp [blockPerm]
  map_mul' c₁ c₂ := by
    ext g
    rcases g with i | i
    · change (.r (i + (Multiplicative.toAdd (c₁ * c₂)).1) : DihedralGroup p) =
        .r ((i + (Multiplicative.toAdd c₂).1) + (Multiplicative.toAdd c₁).1)
      rw [toAdd_mul, Prod.fst_add]
      congr 1
      ring
    · change (.sr (i + (Multiplicative.toAdd (c₁ * c₂)).2) : DihedralGroup p) =
        .sr ((i + (Multiplicative.toAdd c₂).2) + (Multiplicative.toAdd c₁).2)
      rw [toAdd_mul, Prod.snd_add]
      congr 1
      ring

@[simp] private lemma blockHom_r (p : ℕ) (c : ZMod p × ZMod p) (i : ZMod p) :
    blockHom p (Multiplicative.ofAdd c) (.r i) = .r (i + c.1) := rfl

@[simp] private lemma blockHom_sr (p : ℕ) (c : ZMod p × ZMod p) (i : ZMod p) :
    blockHom p (Multiplicative.ofAdd c) (.sr i) = .sr (i + c.2) := rfl

private lemma mulLeft_r_one_eq_blockHom (p : ℕ) :
    Equiv.mulLeft (.r 1 : DihedralGroup p) = blockHom p (Multiplicative.ofAdd (1, -1)) := by
  ext g
  rcases g with i | i <;> simp [sub_eq_add_neg, add_comm]

private lemma blockHom_nsmul (p : ℕ) (c : ZMod p × ZMod p) (n : ℕ) :
    (blockHom p (Multiplicative.ofAdd c)) ^ n = blockHom p (Multiplicative.ofAdd (n • c)) := by
  rw [← map_pow]
  congr 1

private lemma blockHom_zsmul (p : ℕ) (c : ZMod p × ZMod p) (n : ℤ) :
    (blockHom p (Multiplicative.ofAdd c)) ^ n = blockHom p (Multiplicative.ofAdd (n • c)) := by
  rw [← map_zpow]
  congr 1

private lemma mulLeft_r_one_zpow_r (p : ℕ) (k : ℤ) (i : ZMod p) :
    ((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (.r i) = .r (i + k) := by
  rw [mulLeft_r_one_eq_blockHom, blockHom_zsmul]
  simp

private lemma mulLeft_r_one_zpow_sr (p : ℕ) (k : ℤ) (i : ZMod p) :
    ((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (.sr i) = .sr (i - k) := by
  rw [mulLeft_r_one_eq_blockHom, blockHom_zsmul]
  simp [sub_eq_add_neg]

private lemma orbit_zpowers_r_one_eq {p : ℕ} [Fact p.Prime] (g : DihedralGroup p) :
    MulAction.orbit (Subgroup.zpowers (Equiv.mulLeft (.r 1 : DihedralGroup p))) g =
      {x : DihedralGroup p | parityTag x = parityTag g} := by
  ext x
  simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, rfl⟩
    rcases g with i | i
    · change parityTag (((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (.r i)) =
        parityTag (.r i)
      rw [mulLeft_r_one_zpow_r]; rfl
    · change parityTag (((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (.sr i)) =
        parityTag (.sr i)
      rw [mulLeft_r_one_zpow_sr]; rfl
  · intro hx
    rcases g with i | i <;> rcases x with j | j <;> simp only [parityTag] at hx
    · refine ⟨⟨(Equiv.mulLeft (.r 1)) ^ (ZMod.cast (j - i) : ℤ), ⟨_, rfl⟩⟩, ?_⟩
      change ((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ (ZMod.cast (j - i) : ℤ)) (.r i) = .r j
      rw [mulLeft_r_one_zpow_r]
      simp
    · cases hx
    · cases hx
    · refine ⟨⟨(Equiv.mulLeft (.r 1)) ^ (ZMod.cast (i - j) : ℤ), ⟨_, rfl⟩⟩, ?_⟩
      change ((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ (ZMod.cast (i - j) : ℤ)) (.sr i) = .sr j
      rw [mulLeft_r_one_zpow_sr]
      simp

private lemma natCard_parity_fiber {p : ℕ} (b : Bool) :
    Nat.card {x : DihedralGroup p | parityTag x = b} = p := by
  cases b
  · let e : ZMod p ≃ {x : DihedralGroup p | parityTag x = false} :=
      { toFun := fun i ↦ ⟨.r i, rfl⟩
        invFun | ⟨.r i, _⟩ => i | ⟨.sr _, h⟩ => by cases h
        left_inv := fun _ ↦ rfl
        right_inv | ⟨.r _, _⟩ => rfl | ⟨.sr _, h⟩ => by cases h }
    rw [← Nat.card_congr e, Nat.card_zmod]
  · let e : ZMod p ≃ {x : DihedralGroup p | parityTag x = true} :=
      { toFun := fun i ↦ ⟨.sr i, rfl⟩
        invFun | ⟨.sr i, _⟩ => i | ⟨.r _, h⟩ => by cases h
        left_inv := fun _ ↦ rfl
        right_inv | ⟨.sr _, _⟩ => rfl | ⟨.r _, h⟩ => by cases h }
    rw [← Nat.card_congr e, Nat.card_zmod]

private lemma isPGroup_le_blockRange {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    {K : Subgroup (Equiv.Perm (DihedralGroup p))} (hK : IsPGroup p K)
    (hr : Equiv.mulLeft (.r 1 : DihedralGroup p) ∈ K) : K ≤ (blockHom p).range := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have horb_tag (τ : K) (g : DihedralGroup p) : parityTag (τ.val g) = parityTag g := by
    let P₁ := Subgroup.zpowers (Equiv.mulLeft (.r 1 : DihedralGroup p))
    have hP₁_le : P₁ ≤ K := Subgroup.zpowers_le.mpr hr
    have hcard_P₁ : Nat.card (MulAction.orbit P₁ g) = p := by
      rw [orbit_zpowers_r_one_eq, natCard_parity_fiber]
    have hsub : MulAction.orbit P₁ g ⊆ MulAction.orbit K g :=
      fun _ ⟨⟨f, hf⟩, hx⟩ ↦ ⟨⟨f, hP₁_le hf⟩, hx⟩
    have hdvd_K : Nat.card (MulAction.orbit K g) ∣ Nat.card K := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K g), ← Subgroup.index_eq_card]
      exact Subgroup.index_dvd_card _
    obtain ⟨m, hmK⟩ := IsPGroup.iff_card.mp hK
    have hcard_ge : p ≤ Nat.card (MulAction.orbit K g) := by
      have hle := Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_P₁] at hle
    have hlt_p2 : Nat.card (MulAction.orbit K g) < p ^ 2 := by
      calc Nat.card (MulAction.orbit K g) ≤ Nat.card (DihedralGroup p) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = 2 * p := DihedralGroup.nat_card
        _ < p ^ 2 := by nlinarith
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (hmK ▸ hdvd_K)
    have hk_ne0 : k ≠ 0 := fun hk0 ↦ by rw [hk_eq, hk0, pow_zero] at hcard_ge; omega
    have hk_lt2 : k < 2 := by
      by_contra hge2
      push Not at hge2
      exact Nat.not_le_of_lt hlt_p2 (Nat.le_of_dvd (by rw [hk_eq]; exact pow_pos hp.pos k)
        (hk_eq ▸ Nat.pow_dvd_pow p hge2))
    have hk1 : k = 1 := by omega
    have heq_orb : MulAction.orbit P₁ g = MulAction.orbit K g :=
      Set.eq_of_subset_of_card_le hsub
        (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk_eq, hk1, pow_one,
          hcard_P₁])
    have hmem : τ.val g ∈ MulAction.orbit P₁ g := heq_orb.symm ▸ ⟨τ, rfl⟩
    rw [orbit_zpowers_r_one_eq] at hmem
    exact hmem
  intro τ hτ
  let rotVal : DihedralGroup p → ZMod p
    | .r i => i
    | .sr i => i
  have hfix_r (f : K) (i : ZMod p) : f.val (.r i) = .r (rotVal (f.val (.r i))) := by
    have ht := horb_tag f (.r i)
    rcases h : f.val (.r i) with j | j
    · rfl
    · rw [h] at ht; cases ht
  have hfix_sr (f : K) (i : ZMod p) : f.val (.sr i) = .sr (rotVal (f.val (.sr i))) := by
    have ht := horb_tag f (.sr i)
    rcases h : f.val (.sr i) with j | j
    · rw [h] at ht; cases ht
    · rfl
  let restrictRot : K →* Equiv.Perm (ZMod p) :=
    { toFun := fun f ↦
        { toFun := fun i ↦ rotVal (f.val (.r i))
          invFun := fun i ↦ rotVal ((f⁻¹).val (.r i))
          left_inv := fun i ↦ by
            have hinv : f.val⁻¹ (f.val (.r i)) = .r i := Equiv.symm_apply_apply f.val _
            rw [hfix_r f i] at hinv
            exact congrArg rotVal hinv
          right_inv := fun i ↦ by
            have hinv : f.val ((f⁻¹).val (.r i)) = .r i := Equiv.apply_symm_apply f.val _
            rw [hfix_r f⁻¹ i] at hinv
            exact congrArg rotVal hinv }
      map_one' := by ext i; rfl
      map_mul' := fun f₁ f₂ ↦ by
        ext i; dsimp
        change rotVal (f₁.val (f₂.val (.r i))) = rotVal (f₁.val (.r (rotVal (f₂.val (.r i)))))
        rw [← hfix_r f₂ i] }
  let restrictSr : K →* Equiv.Perm (ZMod p) :=
    { toFun := fun f ↦
        { toFun := fun i ↦ rotVal (f.val (.sr i))
          invFun := fun i ↦ rotVal ((f⁻¹).val (.sr i))
          left_inv := fun i ↦ by
            have hinv : f.val⁻¹ (f.val (.sr i)) = .sr i := Equiv.symm_apply_apply f.val _
            rw [hfix_sr f i] at hinv
            exact congrArg rotVal hinv
          right_inv := fun i ↦ by
            have hinv : f.val ((f⁻¹).val (.sr i)) = .sr i := Equiv.apply_symm_apply f.val _
            rw [hfix_sr f⁻¹ i] at hinv
            exact congrArg rotVal hinv }
      map_one' := by ext i; rfl
      map_mul' := fun f₁ f₂ ↦ by
        ext i; dsimp
        change rotVal (f₁.val (f₂.val (.sr i))) = rotVal (f₁.val (.sr (rotVal (f₂.val (.sr i)))))
        rw [← hfix_sr f₂ i] }
  have hpow_ar (n : ℕ) (i : ZMod p) :
      ((Equiv.addRight (1 : ZMod p)) ^ n) i = i + (n : ZMod p) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_assoc]
  have hord_ar : orderOf (Equiv.addRight (1 : ZMod p)) = p := by
    refine orderOf_eq_prime (by ext i; rw [hpow_ar]; simp) ?_
    intro h1
    have := DFunLike.congr_fun h1 0
    simp at this
  have hsingle (psi : K →* Equiv.Perm (ZMod p))
      (h1psi : Equiv.addRight (1 : ZMod p) ∈ psi.range) :
      ∃ c : ZMod p, psi ⟨τ, hτ⟩ = Equiv.addRight c := by
    let Kj := psi.range
    have hcard_ge : p ≤ Nat.card Kj := by
      have hdvd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr h1psi)
      rw [Nat.card_zpowers, hord_ar] at hdvd
      exact Nat.le_of_dvd Nat.card_pos hdvd
    have hKj : IsPGroup p Kj := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hK
      have hdvd : Nat.card Kj ∣ p ^ n := by
        rw [← hn, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange psi).toEquiv]
        exact Subgroup.card_quotient_dvd_card psi.ker
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact IsPGroup.iff_card.mpr ⟨m, hm⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hKj
    have hcard_perm : Nat.card (Equiv.Perm (ZMod p)) = p ! := by rw [Nat.card_perm, Nat.card_zmod]
    have hdvd_fact : Nat.card Kj ∣ p ! := by
      have h := Subgroup.card_subgroup_dvd_card Kj
      rwa [hcard_perm] at h
    rw [hm] at hdvd_fact
    have hm_lt2 : m < 2 := by
      by_contra hge2
      push Not at hge2
      have hp2 : p ^ 2 ∣ p ! := (Nat.pow_dvd_pow p hge2).trans hdvd_fact
      have hp2' : p * p ∣ p * (p - 1)! := by simpa [sq, Nat.mul_factorial_pred hp.ne_zero] using hp2
      have hle_pred : p ≤ p - 1 := hp.dvd_factorial.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hp2')
      omega
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ by rw [hm, hm0, pow_zero] at hcard_ge; omega
    have heq : Subgroup.zpowers (Equiv.addRight (1 : ZMod p)) = Kj :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h1psi)
        (by rw [hm, show m = 1 by omega, pow_one, Nat.card_zpowers, hord_ar])
    have hmem_Kj : psi ⟨τ, hτ⟩ ∈ Kj := ⟨⟨τ, hτ⟩, rfl⟩
    rw [← heq] at hmem_Kj
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem_Kj
    refine ⟨(k : ZMod p), ?_⟩
    rw [← hk]
    ext i
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      exact hpow_ar n i
    | negSucc n =>
      rw [zpow_negSucc]
      apply (Equiv.addRight (1 : ZMod p) ^ (n + 1)).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hpow_ar]
      simp [add_assoc]
  obtain ⟨c₀, hc₀⟩ := hsingle restrictRot
    ⟨⟨Equiv.mulLeft (.r 1), hr⟩, by ext i; simp [restrictRot, rotVal, add_comm]⟩
  have h1Sr : Equiv.addRight (1 : ZMod p) ∈ restrictSr.range := by
    have hm1 : restrictSr ⟨Equiv.mulLeft (.r 1), hr⟩ = (Equiv.addRight (1 : ZMod p))⁻¹ := by
      ext i
      simp [restrictSr, rotVal, sub_eq_add_neg]
    simpa [hm1] using restrictSr.range.inv_mem ⟨⟨Equiv.mulLeft (.r 1), hr⟩, rfl⟩
  obtain ⟨c₁, hc₁⟩ := hsingle restrictSr h1Sr
  refine ⟨Multiplicative.ofAdd (c₀, c₁), ?_⟩
  ext g
  rcases g with i | i
  · have hi := DFunLike.congr_fun hc₀ i
    change rotVal (τ (.r i)) = i + c₀ at hi
    rw [blockHom_r, hfix_r ⟨τ, hτ⟩ i, hi]
  · have hi := DFunLike.congr_fun hc₁ i
    change rotVal (τ (.sr i)) = i + c₁ at hi
    rw [blockHom_sr, hfix_sr ⟨τ, hτ⟩ i, hi]

private lemma zmod_prime_eq_empty_or_univ_of_add_mem_iff {p : ℕ} [Fact p.Prime]
    {E : Set (ZMod p)} {δ : ZMod p} (hδ : δ ≠ 0) (hinv : ∀ d : ZMod p, d + δ ∈ E ↔ d ∈ E) :
    E = ∅ ∨ E = Set.univ := by
  by_cases hemp : E = ∅
  · exact .inl hemp
  · right
    obtain ⟨d₀, hd₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
    have hnat (n : ℕ) : d₀ + (n : ZMod p) * δ ∈ E := by
      induction n with
      | zero => simpa using hd₀
      | succ n ih => push_cast; rw [add_mul, one_mul, ← add_assoc]; exact (hinv _).mpr ih
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    let n : ℕ := ((x - d₀) * δ⁻¹).val
    have hx : d₀ + (n : ZMod p) * δ = x := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ, mul_one, add_sub_cancel]
    exact hx ▸ hnat n

private lemma reflection_slice_eq_empty_or_univ {p : ℕ} [Fact p.Prime]
    {S : Set (DihedralGroup p)}
    (hblock : (blockHom p).range ≤ Digraph.cayleyAutSubgroup (DihedralGroup p) S) :
    {d : ZMod p | (.sr d : DihedralGroup p) ∈ S} = ∅ ∨
      {d : ZMod p | (.sr d : DihedralGroup p) ∈ S} = Set.univ := by
  refine zmod_prime_eq_empty_or_univ_of_add_mem_iff one_ne_zero fun d ↦ ?_
  have hmem : blockHom p (Multiplicative.ofAdd (0, 1)) ∈
      Digraph.cayleyAutSubgroup (DihedralGroup p) S := hblock ⟨_, rfl⟩
  have hadj := hmem (.r 0) (.sr d)
  rw [Digraph.cayley_adj, Digraph.cayley_adj, blockHom_r, blockHom_sr] at hadj
  simp only [add_zero, r_zero, inv_one, one_mul] at hadj
  change (.sr (d + 1) : DihedralGroup p) ∈ S ↔ (.sr d : DihedralGroup p) ∈ S
  exact hadj

private lemma exists_conj_zpowers_r_one {p : ℕ} (hp : p.Prime)
    {S : Set (DihedralGroup p)} {x₂' y₂' : Equiv.Perm (DihedralGroup p)}
    (hx₂'A : x₂' ∈ Digraph.cayleyAutSubgroup (DihedralGroup p) S)
    (hy₂'A : y₂' ∈ Digraph.cayleyAutSubgroup (DihedralGroup p) S)
    {c₀ c₁ : ZMod p} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hc₂_block : blockHom p (Multiplicative.ofAdd (c₀, c₁)) = x₂')
    {s₀ : ZMod p}
    (hy₂'_r : ∀ i : ZMod p, y₂' (.r i) = .sr (s₀ - c₁ * c₀⁻¹ * i)) :
    ∃ ψ₁ : Digraph.cayleyAutSubgroup (DihedralGroup p) S,
      ψ₁.val * x₂' * ψ₁.val⁻¹ ∈ Subgroup.zpowers (Equiv.mulLeft (.r 1 : DihedralGroup p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let G := DihedralGroup p
  let A := Digraph.cayleyAutSubgroup G S
  let x₁ : Equiv.Perm G := Equiv.mulLeft (.r 1)
  have hx₁A : x₁ ∈ A := Group.leftMulSubgroup_le_cayleyAutSubgroup G S ⟨.r 1, rfl⟩
  let P₁ : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₁
  by_cases hanti : c₁ = -c₀
  · refine ⟨1, ⟨c₀.val, ?_⟩⟩
    simp only [Subgroup.coe_one, one_mul, inv_one, mul_one, ← hc₂_block, mulLeft_r_one_eq_blockHom,
      blockHom_zsmul]
    congr 2
    have hc₀_smul : (c₀.val : ℤ) • ((1 : ZMod p), (-1 : ZMod p)) = (c₀, c₁) := by
      ext
      · simp [zsmul_eq_mul]
      · simp [zsmul_eq_mul, hanti]
    exact congrArg Multiplicative.ofAdd hc₀_smul
  · let inV (c : ZMod p × ZMod p) : Prop := blockHom p (Multiplicative.ofAdd c) ∈ A
    have hV_add {d₁ d₂ : ZMod p × ZMod p} (h1 : inV d₁) (h2 : inV d₂) : inV (d₁ + d₂) := by
      change blockHom p (Multiplicative.ofAdd (d₁ + d₂)) ∈ A
      rw [ofAdd_add, map_mul]
      exact A.mul_mem h1 h2
    have hV_neg {d : ZMod p × ZMod p} (h : inV d) : inV (-d) := by
      change blockHom p (Multiplicative.ofAdd (-d)) ∈ A
      rw [ofAdd_neg, map_inv]
      exact A.inv_mem h
    have hV_sub {d₁ d₂ : ZMod p × ZMod p} (h1 : inV d₁) (h2 : inV d₂) : inV (d₁ - d₂) := by
      rw [sub_eq_add_neg]
      exact hV_add h1 (hV_neg h2)
    have hV_smul (r : ZMod p) {d : ZMod p × ZMod p} (h : inV d) : inV (r • d) := by
      have hrd : r • d = r.val • d := by ext <;> simp
      change blockHom p (Multiplicative.ofAdd (r • d)) ∈ A
      rw [hrd, ← blockHom_nsmul]
      exact A.pow_mem h r.val
    have hV_gen1 : inV (1, -1) := by
      change blockHom p (Multiplicative.ofAdd (1, -1)) ∈ A
      rw [← mulLeft_r_one_eq_blockHom]
      exact hx₁A
    have hV_gen2 : inV (c₀, c₁) := by
      dsimp only [inV]
      rw [hc₂_block]
      exact hx₂'A
    have hsum_ne : c₀ + c₁ ≠ 0 := fun h0 ↦ hanti (eq_neg_of_add_eq_zero_right h0)
    have hV_e1 : inV (1, 0) := by
      convert hV_smul (c₀ + c₁)⁻¹ (hV_add hV_gen2 (hV_smul c₁ hV_gen1)) using 1
      ext
      · simp [inv_mul_cancel₀ hsum_ne]
      · simp
    have hV_e2 : inV (0, 1) := by
      convert hV_sub hV_e1 hV_gen1 using 1
      ext <;> simp
    have hblock : (blockHom p).range ≤ A := by
      rintro _ ⟨d_in, rfl⟩
      have hdecomp :
          d_in = Multiplicative.ofAdd (d_in.toAdd.1 • (1, 0) + d_in.toAdd.2 • (0, 1)) := by
        apply Multiplicative.toAdd.injective
        ext <;> simp
      rw [hdecomp]
      exact hV_add (hV_smul _ hV_e1) (hV_smul _ hV_e2)
    have hsr_slice := reflection_slice_eq_empty_or_univ hblock
    let lam : ZMod p := -c₀ * c₁⁻¹
    have hlam : lam ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc₀) (inv_ne_zero hc₁)
    have hdiag_r (d : ZMod p) : (.r d : G) ∈ S ↔ (.r (lam * d) : G) ∈ S := by
      suffices hinv_d : ∀ d : ZMod p, (.r d : G) ∈ S ↔ (.r (lam⁻¹ * d) : G) ∈ S by
        simpa [← mul_assoc, inv_mul_cancel₀ hlam] using (hinv_d (lam * d)).symm
      intro d
      have hadj := hy₂'A (.r 0) (.r d)
      simp only [Digraph.cayley_adj, hy₂'_r, inv_r, neg_zero, r_mul_r, zero_add, inv_sr,
        sr_mul_sr, mul_zero, sub_zero] at hadj
      have hlam_inv : -c₁ * c₀⁻¹ = lam⁻¹ := by
        dsimp only [lam]
        rw [mul_inv_rev, inv_inv, inv_neg]
        ring
      have harg : s₀ - c₁ * c₀⁻¹ * d - s₀ = lam⁻¹ * d := by
        rw [← hlam_inv]
        ring
      rw [harg] at hadj
      exact hadj.symm
    let τ_scale : Equiv.Perm G :=
      { toFun
          | .r i => .r i
          | .sr i => .sr (lam * i)
        invFun
          | .r i => .r i
          | .sr i => .sr (lam⁻¹ * i)
        left_inv
          | .r _ => rfl
          | .sr i => by simp [← mul_assoc, inv_mul_cancel₀ hlam]
        right_inv
          | .r _ => rfl
          | .sr i => by simp [← mul_assoc, mul_inv_cancel₀ hlam] }
    have hτ_scaleA : τ_scale ∈ A := by
      intro x y
      simp only [Digraph.cayley_adj]
      rcases x with i₁ | i₁ <;> rcases y with i₂ | i₂
      · rfl
      · simp only [τ_scale, Equiv.coe_fn_mk]
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr,
          sub_neg_eq_add, sub_neg_eq_add]
        rcases hsr_slice with hemp | huniv
        · have h1 : (.sr (lam * i₂ + i₁) : G) ∉ S := fun h ↦ by
            have hm : lam * i₂ + i₁ ∈ {d : ZMod p | (.sr d : G) ∈ S} := h
            rw [hemp] at hm
            exact hm
          have h2 : (.sr (i₂ + i₁) : G) ∉ S := fun h ↦ by
            have hm : i₂ + i₁ ∈ {d : ZMod p | (.sr d : G) ∈ S} := h
            rw [hemp] at hm
            exact hm
          exact iff_of_false h1 h2
        · have h1 : (.sr (lam * i₂ + i₁) : G) ∈ S := by
            change lam * i₂ + i₁ ∈ {d : ZMod p | (.sr d : G) ∈ S}
            rw [huniv]
            trivial
          have h2 : (.sr (i₂ + i₁) : G) ∈ S := by
            change i₂ + i₁ ∈ {d : ZMod p | (.sr d : G) ∈ S}
            rw [huniv]
            trivial
          exact iff_of_true h1 h2
      · simp only [τ_scale, Equiv.coe_fn_mk]
        change (.sr (lam * i₁ + i₂) : G) ∈ S ↔ (.sr (i₁ + i₂) : G) ∈ S
        rcases hsr_slice with hemp | huniv
        · have h1 : (.sr (lam * i₁ + i₂) : G) ∉ S := fun h ↦ by
            have hm : lam * i₁ + i₂ ∈ {d : ZMod p | (.sr d : G) ∈ S} := h
            rw [hemp] at hm
            exact hm
          have h2 : (.sr (i₁ + i₂) : G) ∉ S := fun h ↦ by
            have hm : i₁ + i₂ ∈ {d : ZMod p | (.sr d : G) ∈ S} := h
            rw [hemp] at hm
            exact hm
          exact iff_of_false h1 h2
        · have h1 : (.sr (lam * i₁ + i₂) : G) ∈ S := by
            change lam * i₁ + i₂ ∈ {d : ZMod p | (.sr d : G) ∈ S}
            rw [huniv]
            trivial
          have h2 : (.sr (i₁ + i₂) : G) ∈ S := by
            change i₁ + i₂ ∈ {d : ZMod p | (.sr d : G) ∈ S}
            rw [huniv]
            trivial
          exact iff_of_true h1 h2
      · simp only [τ_scale, Equiv.coe_fn_mk]
        change (.r (lam * i₂ - lam * i₁) : G) ∈ S ↔ (.r (i₂ - i₁) : G) ∈ S
        rw [← mul_sub]
        exact (hdiag_r (i₂ - i₁)).symm
    refine ⟨⟨τ_scale, hτ_scaleA⟩, ⟨c₀.val, ?_⟩⟩
    dsimp only
    rw [mulLeft_r_one_eq_blockHom, blockHom_zsmul]
    ext g
    rcases g with i | i
    · rw [blockHom_r, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hc₂_block]
      simp [τ_scale]
    · rw [blockHom_sr, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hc₂_block]
      have hinv_sr : τ_scale⁻¹ (.sr i) = .sr (lam⁻¹ * i) := rfl
      rw [hinv_sr, blockHom_sr]
      change (.sr (i + ((c₀.val : ℤ) • ((1 : ZMod p), (-1 : ZMod p))).2) : G) =
        .sr (lam * (lam⁻¹ * i + c₁))
      have hsnd : ((c₀.val : ℤ) • ((1 : ZMod p), (-1 : ZMod p))).2 = -c₀ := by
        change (c₀.val : ℤ) • (-1 : ZMod p) = -c₀
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, mul_one]
      rw [hsnd]
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
      congr 1
      dsimp only [lam]
      calc i + -c₀ = i + (-c₀ * c₁⁻¹) * c₁ := by
            rw [mul_assoc, inv_mul_cancel₀ hc₁, mul_one]

private def mulEquivSubgroupMap {G H : Type*} [Group G] [Group H] (e : G ≃* H) (K : Subgroup G) :
    K ≃* K.map e.toMonoidHom where
  toFun x := ⟨e x.val, Subgroup.mem_map_of_mem _ x.property⟩
  invFun y := ⟨e.symm y.val, by obtain ⟨x, hx, hxy⟩ := y.property; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.val x₂.val)

private lemma conj_sr_zero_parityTag_true {p : ℕ} [Fact p.Prime]
    (τ : Equiv.Perm (DihedralGroup p))
    (hx_tag : ∀ z : DihedralGroup p,
      parityTag (MulAut.conj τ (Equiv.mulLeft (.r 1)) z) = parityTag z)
    (hconj : MulAut.conj τ (Equiv.mulLeft (.sr 0)) * MulAut.conj τ (Equiv.mulLeft (.r 1)) *
      (MulAut.conj τ (Equiv.mulLeft (.sr 0)))⁻¹ =
      (MulAut.conj τ (Equiv.mulLeft (.r 1)))⁻¹) :
    parityTag (MulAut.conj τ (Equiv.mulLeft (.sr 0)) (.r 0)) = true := by
  classical
  let x : Equiv.Perm (DihedralGroup p) := MulAut.conj τ (Equiv.mulLeft (.r 1))
  let y : Equiv.Perm (DihedralGroup p) := MulAut.conj τ (Equiv.mulLeft (.sr 0))
  let g : DihedralGroup p := τ⁻¹ (.sr 0) * (τ⁻¹ (.r 0))⁻¹
  have hrg' : MulAut.conj τ (Equiv.mulLeft g) (.r 0) = .sr 0 := by
    simp [g, MulAut.conj_apply]
  have htag_y : parityTag (y (.r 0)) = true ∨ parityTag (y (.r 0)) = false := by
    cases parityTag (y (.r 0)) <;> simp
  rcases htag_y with ht | hf
  · exact ht
  · exfalso
    have hx_pow_tag (n : ℕ) (z : DihedralGroup p) : parityTag ((x ^ n) z) = parityTag z := by
      induction n generalizing z with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hx_tag, ih]
    have hx_inv_tag (n : ℕ) (z : DihedralGroup p) : parityTag (((x⁻¹) ^ n) z) = parityTag z := by
      induction n generalizing z with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        have h1 := hx_tag (x⁻¹ z)
        change parityTag (x (x.symm z)) = parityTag (x⁻¹ z) at h1
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
    have hyx_pow (n : ℕ) : y * x ^ n = (x⁻¹) ^ n * y := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hyx1 : y * x = x⁻¹ * y := by
          calc y * x = (y * x * y⁻¹) * y := by simp [mul_assoc]
            _ = x⁻¹ * y := by rw [hconj]
        calc y * x ^ (n + 1) = (y * x ^ n) * x := by rw [pow_succ, mul_assoc]
          _ = (x⁻¹) ^ n * (y * x) := by rw [ih, mul_assoc]
          _ = (x⁻¹) ^ (n + 1) * y := by rw [hyx1, pow_succ, mul_assoc]
    have horb_x : MulAction.orbit (Subgroup.zpowers x) (.r 0) =
        {z : DihedralGroup p | parityTag z = false} := by
      have hsub : MulAction.orbit (Subgroup.zpowers x) (.r 0) ⊆
          {z : DihedralGroup p | parityTag z = false} := by
        rintro _ ⟨⟨_, k, rfl⟩, rfl⟩
        cases k with
        | ofNat n => exact hx_pow_tag n (.r 0)
        | negSucc n =>
          change parityTag (((x ^ (n + 1))⁻¹) (.r 0)) = false
          rw [← inv_pow]
          exact hx_inv_tag (n + 1) (.r 0)
      let P₀ := Subgroup.zpowers (Equiv.mulLeft (.r 1 : DihedralGroup p))
      have heq : MulAction.orbit (Subgroup.zpowers x) (.r 0) =
          τ '' MulAction.orbit P₀ (τ⁻¹ (.r 0)) := by
        ext z
        simp only [MulAction.mem_orbit_iff, Set.mem_image]
        constructor
        · rintro ⟨⟨_, k, rfl⟩, rfl⟩
          refine ⟨((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (τ⁻¹ (.r 0)),
            ⟨⟨_, ⟨k, rfl⟩⟩, rfl⟩, ?_⟩
          change τ (((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (τ⁻¹ (.r 0))) = (x ^ k) (.r 0)
          dsimp only [x]
          rw [← map_zpow]
          simp [MulAut.conj_apply]
        · rintro ⟨w, ⟨⟨_, k, rfl⟩, rfl⟩, rfl⟩
          refine ⟨⟨x ^ k, ⟨k, rfl⟩⟩, ?_⟩
          change (x ^ k) (.r 0) = τ (((Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ k) (τ⁻¹ (.r 0)))
          dsimp only [x]
          rw [← map_zpow]
          simp [MulAut.conj_apply]
      have hcard :
          Nat.card (MulAction.orbit (Subgroup.zpowers x) (DihedralGroup.r (0 : ZMod p))) = p := by
        rw [heq,
          Nat.card_image_of_injective (s := MulAction.orbit P₀ (τ⁻¹ (DihedralGroup.r (0 : ZMod p))))
            τ.injective,
          orbit_zpowers_r_one_eq, natCard_parity_fiber]
      exact Set.eq_of_subset_of_card_le hsub
        (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
          natCard_parity_fiber])
    rcases h : g with i | i
    · have hi : (.r i : DihedralGroup p) = (.r 1 : DihedralGroup p) ^ i.val := by simp
      have hmul : Equiv.mulLeft g = (Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ i.val := by
        rw [h]
        change Group.mulLeftPermHom (DihedralGroup p) (.r i) =
          (Group.mulLeftPermHom (DihedralGroup p) (.r 1)) ^ i.val
        rw [hi, map_pow]
      rw [hmul, map_pow] at hrg'
      have ht := congrArg parityTag hrg'
      rw [hx_pow_tag] at ht
      cases ht
    · have hi : (.sr i : DihedralGroup p) = .sr 0 * (.r 1 : DihedralGroup p) ^ i.val := by simp
      have hmul : Equiv.mulLeft g = Equiv.mulLeft (.sr 0 : DihedralGroup p) *
          (Equiv.mulLeft (.r 1 : DihedralGroup p)) ^ i.val := by
        rw [h]
        change Group.mulLeftPermHom (DihedralGroup p) (.sr i) =
          Group.mulLeftPermHom (DihedralGroup p) (.sr 0) *
            (Group.mulLeftPermHom (DihedralGroup p) (.r 1)) ^ i.val
        rw [hi, map_mul, map_pow]
      rw [hmul, map_mul, map_pow, Equiv.Perm.mul_apply] at hrg'
      have hw_mem : (x ^ i.val) (.r 0) ∈ MulAction.orbit (Subgroup.zpowers x) (.r 0) := by
        rw [horb_x]
        exact hx_pow_tag i.val (.r 0)
      obtain ⟨⟨_, k, rfl⟩, hk_eq⟩ := hw_mem
      have hord_x : orderOf x = p := by
        change orderOf ((MulAut.conj τ).toMonoidHom (Equiv.mulLeft (.r 1))) = p
        rw [orderOf_injective (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective]
        change orderOf (Group.mulLeftPermHom (DihedralGroup p) (.r 1)) = p
        rw [orderOf_injective _ (Group.mulLeftPermHom_injective (DihedralGroup p)),
          DihedralGroup.orderOf_r_one]
      have hxp : (x ^ (p : ℤ)) = 1 := by
        rw [zpow_natCast]
        exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hord_x])
      let m : ℕ := (k % (p : ℤ)).toNat
      have hm_eq : (m : ℤ) = k % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      have hxk_eq : (x ^ k) (.r 0) = (x ^ m) (.r 0) := by
        have hk_div : k = (p : ℤ) * (k / (p : ℤ)) + (m : ℤ) := by
          rw [hm_eq]; exact (Int.mul_ediv_add_emod k p).symm
        rw [hk_div, zpow_add, zpow_mul, hxp, one_zpow, one_mul, zpow_natCast]
      change (x ^ k) (.r 0) = (x ^ i.val) (.r 0) at hk_eq
      change y ((x ^ i.val) (.r 0)) = .sr 0 at hrg'
      rw [← hk_eq, hxk_eq, ← Equiv.Perm.mul_apply, hyx_pow m, Equiv.Perm.mul_apply] at hrg'
      have ht := congrArg parityTag hrg'
      rw [hx_inv_tag, hf] at ht
      cases ht

private lemma isDCIGroup_of_odd_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    Group.IsDCIGroup (DihedralGroup p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Group.isDCIGroup_of_forall_conj_in_cayleyAutSubgroup
  intro S f_iso hle
  let G := DihedralGroup p
  let A := Digraph.cayleyAutSubgroup G S
  let R₁ := Group.leftMulSubgroup G
  let R₂ := R₁.map (MulAut.conj f_iso⁻¹).toMonoidHom
  have hR₁A : R₁ ≤ A := Group.leftMulSubgroup_le_cayleyAutSubgroup G S
  let x₁ : Equiv.Perm G := Equiv.mulLeft (.r 1)
  let y₁ : Equiv.Perm G := Equiv.mulLeft (.sr 0)
  have hx₁R₁ : x₁ ∈ R₁ := ⟨.r 1, rfl⟩
  have hy₁R₁ : y₁ ∈ R₁ := ⟨.sr 0, rfl⟩
  have hx₁A : x₁ ∈ A := hR₁A hx₁R₁
  have hy₁A : y₁ ∈ A := hR₁A hy₁R₁
  let P₁ : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₁
  have hP₁A : P₁ ≤ A := Subgroup.zpowers_le.mpr hx₁A
  have hx₁_ord : orderOf x₁ = p := by
    change orderOf (Group.mulLeftPermHom G (.r 1)) = p
    rw [orderOf_injective _ (Group.mulLeftPermHom_injective G), DihedralGroup.orderOf_r_one]
  have hy₁_sq : y₁ ^ 2 = 1 := by
    ext g
    change (.sr 0 * (.sr 0 * g) : G) = g
    rw [← mul_assoc, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero, one_mul]
  have hconj₁ : y₁ * x₁ * y₁⁻¹ = x₁⁻¹ := by
    ext g
    change (.sr 0 * (.r 1 * ((.sr 0)⁻¹ * g)) : G) = (.r 1)⁻¹ * g
    rw [← mul_assoc, ← mul_assoc, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, DihedralGroup.inv_r]
    congr 1
    abel_nf
  have hP₁_p : IsPGroup p (P₁.subgroupOf A) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₁A).toEquiv, Nat.card_zpowers, hx₁_ord,
      pow_one])
  obtain ⟨Q₀, hP₁_le_Q₀⟩ := hP₁_p.exists_le_sylow
  have hQ₀_le_block : Q₀.map A.subtype ≤ (blockHom p).range :=
    isPGroup_le_blockRange hp h3 (Q₀.isPGroup.map A.subtype)
      ⟨⟨x₁, hx₁A⟩, hP₁_le_Q₀ (Subgroup.mem_zpowers x₁), rfl⟩
  let x₂ : Equiv.Perm G := f_iso⁻¹ * x₁ * f_iso
  let y₂ : Equiv.Perm G := f_iso⁻¹ * y₁ * f_iso
  have hx₂A : x₂ ∈ A := hle ⟨x₁, hx₁R₁, rfl⟩
  have hy₂A : y₂ ∈ A := hle ⟨y₁, hy₁R₁, rfl⟩
  let P₂ : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₂
  have hP₂A : P₂ ≤ A := Subgroup.zpowers_le.mpr hx₂A
  have hx₂_ord : orderOf x₂ = p := by
    change orderOf ((MulAut.conj f_iso⁻¹).toMonoidHom x₁) = p
    rw [orderOf_injective (MulAut.conj f_iso⁻¹).toMonoidHom (MulAut.conj f_iso⁻¹).injective,
      hx₁_ord]
  have hP₂_p : IsPGroup p (P₂.subgroupOf A) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₂A).toEquiv, Nat.card_zpowers, hx₂_ord,
      pow_one])
  obtain ⟨Q₂, hP₂_le_Q₂⟩ := hP₂_p.exists_le_sylow
  have : Finite (Sylow p A) :=
    Finite.of_injective (fun Q : Sylow p A ↦ (Q : Set A)) SetLike.coe_injective
  obtain ⟨ψ₀, hψ₀⟩ := MulAction.exists_smul_eq A Q₂ Q₀
  let τ_conj : Equiv.Perm G := ψ₀.val * f_iso⁻¹
  let x₂' : Equiv.Perm G := MulAut.conj τ_conj x₁
  let y₂' : Equiv.Perm G := MulAut.conj τ_conj y₁
  have hx₂'_eq : x₂' = ψ₀.val * x₂ * ψ₀.val⁻¹ := by
      simp [x₂', x₂, τ_conj, MulAut.conj_apply, mul_assoc]
  have hy₂'_eq : y₂' = ψ₀.val * y₂ * ψ₀.val⁻¹ := by
      simp [y₂', y₂, τ_conj, MulAut.conj_apply, mul_assoc]
  have hx₂'A : x₂' ∈ A := hx₂'_eq ▸ A.mul_mem (A.mul_mem ψ₀.property hx₂A) (A.inv_mem ψ₀.property)
  have hy₂'A : y₂' ∈ A := hy₂'_eq ▸ A.mul_mem (A.mul_mem ψ₀.property hy₂A) (A.inv_mem ψ₀.property)
  have hx₂'_Q₀ : x₂' ∈ Q₀.map A.subtype := by
    have hmem_Q₂ : (⟨x₂, hx₂A⟩ : A) ∈ Q₂ := hP₂_le_Q₂ (Subgroup.mem_zpowers x₂)
    have hmem_Q₀ : (⟨x₂', hx₂'A⟩ : A) ∈ Q₀ := by
      rw [← hψ₀]
      exact ⟨⟨x₂, hx₂A⟩, hmem_Q₂, Subtype.ext hx₂'_eq.symm⟩
    exact ⟨⟨x₂', hx₂'A⟩, hmem_Q₀, rfl⟩
  obtain ⟨c₂_mul, hc₂_eq⟩ := hQ₀_le_block hx₂'_Q₀
  let c₀ : ZMod p := c₂_mul.toAdd.1
  let c₁ : ZMod p := c₂_mul.toAdd.2
  have hc₂_block : blockHom p (Multiplicative.ofAdd (c₀, c₁)) = x₂' := hc₂_eq
  have hy₂'_sq : y₂' ^ 2 = 1 := by
    dsimp only [y₂']
    rw [← map_pow, hy₁_sq, map_one]
  have hconj₂' : y₂' * x₂' * y₂'⁻¹ = x₂'⁻¹ := by
    change MulAut.conj τ_conj y₁ * MulAut.conj τ_conj x₁ * (MulAut.conj τ_conj y₁)⁻¹ =
      (MulAut.conj τ_conj x₁)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg (MulAut.conj τ_conj) hconj₁
  let P₂' : Subgroup (Equiv.Perm G) := Subgroup.zpowers x₂'
  have horb_P₂' (g : G) : MulAction.orbit P₂' g = {x : G | parityTag x = parityTag g} := by
    have hsub : MulAction.orbit P₂' g ⊆ {x : G | parityTag x = parityTag g} := by
      rintro _ ⟨⟨_, k, rfl⟩, rfl⟩
      change parityTag ((x₂' ^ k) g) = parityTag g
      rw [← hc₂_block, blockHom_zsmul]
      rcases g with i | i
      · rw [blockHom_r]; rfl
      · rw [blockHom_sr]; rfl
    have heq : MulAction.orbit P₂' g = τ_conj '' MulAction.orbit P₁ (τ_conj⁻¹ g) := by
      ext x
      simp only [MulAction.mem_orbit_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨_, k, rfl⟩, rfl⟩
        refine ⟨(x₁ ^ k) (τ_conj⁻¹ g), ⟨⟨x₁ ^ k, ⟨k, rfl⟩⟩, rfl⟩, ?_⟩
        change τ_conj ((x₁ ^ k) (τ_conj⁻¹ g)) = (x₂' ^ k) g
        dsimp only [x₂']
        rw [← map_zpow]
        simp [MulAut.conj_apply]
      · rintro ⟨y, ⟨⟨_, k, rfl⟩, rfl⟩, rfl⟩
        refine ⟨⟨x₂' ^ k, ⟨k, rfl⟩⟩, ?_⟩
        change (x₂' ^ k) g = τ_conj ((x₁ ^ k) (τ_conj⁻¹ g))
        dsimp only [x₂']
        rw [← map_zpow]
        simp [MulAut.conj_apply]
    have hcard_orb : Nat.card (MulAction.orbit P₂' g) = p := by
      rw [heq, Nat.card_image_of_injective (s := MulAction.orbit P₁ (τ_conj⁻¹ g)) τ_conj.injective,
        orbit_zpowers_r_one_eq, natCard_parity_fiber]
    exact Set.eq_of_subset_of_card_le hsub
      (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_orb,
        natCard_parity_fiber])
  have hc₀ : c₀ ≠ 0 := fun hc₀0 ↦ by
    obtain ⟨⟨_, k, rfl⟩, hk⟩ : (.r 1 : G) ∈ MulAction.orbit P₂' (.r 0) := by rw [horb_P₂']; rfl
    change (x₂' ^ k) (.r 0) = .r 1 at hk
    rw [← hc₂_block, blockHom_zsmul, blockHom_r] at hk
    have h0 : (0 + (k • (c₀, c₁)).1) = 0 := by simp [hc₀0]
    rw [h0] at hk
    injection hk with h01
    exact zero_ne_one h01
  have hc₁ : c₁ ≠ 0 := fun hc₁0 ↦ by
    obtain ⟨⟨_, k, rfl⟩, hk⟩ : (.sr 1 : G) ∈ MulAction.orbit P₂' (.sr 0) := by rw [horb_P₂']; rfl
    change (x₂' ^ k) (.sr 0) = .sr 1 at hk
    rw [← hc₂_block, blockHom_zsmul, blockHom_sr] at hk
    have h0 : (0 + (k • (c₀, c₁)).2) = 0 := by simp [hc₁0]
    rw [h0] at hk
    injection hk with h01
    exact zero_ne_one h01
  have hy₂'_swap : parityTag (y₂' (.r 0)) = true :=
    conj_sr_zero_parityTag_true τ_conj
      (fun z ↦ by
        change parityTag (x₂' z) = parityTag z
        rw [← hc₂_block]
        rcases z with j | j
        · rw [blockHom_r]; rfl
        · rw [blockHom_sr]; rfl)
      hconj₂'
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ZMod p, y₂' (.r 0) = .sr s₀ := by
    rcases h : y₂' (.r 0) with j | j
    · rw [h] at hy₂'_swap; cases hy₂'_swap
    · exact ⟨j, rfl⟩
  have hy₂'_r (i : ZMod p) : y₂' (.r i) = .sr (s₀ - c₁ * c₀⁻¹ * i) := by
    have hyx_pow (n : ℕ) : y₂' * x₂' ^ n = (x₂'⁻¹) ^ n * y₂' := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hyx1 : y₂' * x₂' = x₂'⁻¹ * y₂' := by
          calc y₂' * x₂' = (y₂' * x₂' * y₂'⁻¹) * y₂' := by simp [mul_assoc]
            _ = x₂'⁻¹ * y₂' := by rw [hconj₂']
        calc y₂' * x₂' ^ (n + 1) = (y₂' * x₂' ^ n) * x₂' := by rw [pow_succ, mul_assoc]
          _ = (x₂'⁻¹) ^ n * (y₂' * x₂') := by rw [ih, mul_assoc]
          _ = (x₂'⁻¹) ^ (n + 1) * y₂' := by rw [hyx1, pow_succ, mul_assoc]
    let n : ℕ := (i * c₀⁻¹).val
    have hn : (n : ZMod p) * c₀ = i := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
    have hxn : (x₂' ^ n) (.r 0) = .r i := by
      rw [← hc₂_block, blockHom_nsmul, blockHom_r]
      simp [hn]
    have hnsmul_snd : (n • -(c₀, c₁)).2 = -(n : ZMod p) * c₁ := by
      simp [nsmul_eq_mul]
    rw [← hxn, ← Equiv.Perm.mul_apply, hyx_pow n, Equiv.Perm.mul_apply, hs₀, ← hc₂_block,
      ← map_inv, ← ofAdd_neg, blockHom_nsmul, blockHom_sr, hnsmul_snd, ZMod.natCast_zmod_val]
    congr 1
    ring
  obtain ⟨ψ₁, hconj_x⟩ := exists_conj_zpowers_r_one hp hx₂'A hy₂'A hc₀ hc₁ hc₂_block hy₂'_r
  let ψ : A := ψ₁ * ψ₀
  let τ : Equiv.Perm G := ψ.val * f_iso⁻¹
  let x₃ : Equiv.Perm G := MulAut.conj τ x₁
  let y₃ : Equiv.Perm G := MulAut.conj τ y₁
  have hx₃_eq : x₃ = ψ₁.val * x₂' * ψ₁.val⁻¹ := by
    simp [x₃, x₂', ψ, τ, τ_conj, MulAut.conj_apply, mul_assoc]
  have hy₃_eq : y₃ = ψ₁.val * y₂' * ψ₁.val⁻¹ := by
    simp [y₃, y₂', ψ, τ, τ_conj, MulAut.conj_apply, mul_assoc]
  have hx₃_ord : orderOf x₃ = p := by
    change orderOf ((MulAut.conj τ).toMonoidHom x₁) = p
    rw [orderOf_injective (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective, hx₁_ord]
  have hy₃_sq : y₃ ^ 2 = 1 := by
    dsimp only [y₃]
    rw [← map_pow, hy₁_sq, map_one]
  have hconj₃ : y₃ * x₃ * y₃⁻¹ = x₃⁻¹ := by
    dsimp only [x₃, y₃]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, hconj₁]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx₃_eq ▸ hconj_x)
  have hp_x₁ : (x₁ ^ (p : ℤ)) = 1 := by rw [← hx₁_ord, zpow_natCast, pow_orderOf_eq_one]
  have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦ by
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
    have h1 : x₃ = 1 := by
      rw [← hk, zpow_mul]
      change (x₁ ^ (p : ℤ)) ^ q = 1
      rw [hp_x₁, one_zpow]
    rw [h1, orderOf_one] at hx₃_ord
    exact hp.ne_one hx₃_ord.symm
  have hconj₃_x₁ : y₃ * x₁ * y₃⁻¹ = x₁⁻¹ := by
    let m : ℕ := ((k : ZMod p)⁻¹).val
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m : ℤ) * k - 1) p).mp (by
      push_cast; rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hk_ne, sub_self])
    have hx₁_pow : x₃ ^ m = x₁ := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm k (m : ℤ),
        show (m : ℤ) * k = 1 + (p : ℤ) * q by omega, zpow_add, zpow_one, zpow_mul]
      change x₁ * (x₁ ^ (p : ℤ)) ^ q = x₁
      rw [hp_x₁, one_zpow, mul_one]
    calc y₃ * x₁ * y₃⁻¹ = (y₃ * x₃ * y₃⁻¹) ^ m := by
          change MulAut.conj y₃ x₁ = (MulAut.conj y₃ x₃) ^ m
          rw [← map_pow, hx₁_pow]
      _ = x₁⁻¹ := by rw [hconj₃, inv_pow, hx₁_pow]
  have hy₃_swap : parityTag (y₃ (.r 0)) = true :=
    conj_sr_zero_parityTag_true τ
      (fun z ↦ by
        change parityTag (x₃ z) = parityTag z
        rw [← hk, mulLeft_r_one_eq_blockHom, blockHom_zsmul]
        rcases z with j | j
        · rw [blockHom_r]; rfl
        · rw [blockHom_sr]; rfl)
      hconj₃
  obtain ⟨a, ha⟩ : ∃ a : ZMod p, y₃ (.r 0) = .sr a := by
    rcases h : y₃ (.r 0) with j | j
    · rw [h] at hy₃_swap; cases hy₃_swap
    · exact ⟨j, rfl⟩
  have hy₃_r (i : ZMod p) : y₃ (.r i) = .sr (a + i) := by
    have hpow_conj : y₃ * x₁ ^ i.val = (x₁⁻¹) ^ i.val * y₃ := by
      have hp1 : MulAut.conj y₃ (x₁ ^ i.val) = (y₃ * x₁ * y₃⁻¹) ^ i.val :=
        map_pow (MulAut.conj y₃) x₁ i.val
      calc y₃ * x₁ ^ i.val = MulAut.conj y₃ (x₁ ^ i.val) * y₃ := by
            simp [MulAut.conj_apply, mul_assoc]
        _ = (x₁⁻¹) ^ i.val * y₃ := by
            rw [hp1]; exact congrArg (fun u ↦ u ^ i.val * y₃) hconj₃_x₁
    have hx₁_val : (x₁ ^ i.val) (.r 0) = .r i := by
      rw [← zpow_natCast, mulLeft_r_one_zpow_r]
      simp
    rw [← hx₁_val, ← Equiv.Perm.mul_apply, hpow_conj, Equiv.Perm.mul_apply, ha,
      inv_pow, ← zpow_natCast, ← zpow_neg, mulLeft_r_one_zpow_sr]
    simp [sub_eq_add_neg]
  have hy₃_eq_mulLeft : y₃ = Equiv.mulLeft (.sr a) := by
    ext g
    rcases g with i | i
    · change y₃ (.r i) = .sr a * .r i
      rw [hy₃_r]
      rfl
    · have h1 : y₃ (y₃ (.r (i - a))) = .r (i - a) := by
        rw [← Equiv.Perm.mul_apply, ← sq, hy₃_sq, Equiv.Perm.one_apply]
      rw [hy₃_r, add_sub_cancel] at h1
      exact h1
  refine ⟨ψ, ?_⟩
  have hle_R₁ : (R₂.subgroupOf A).map (MulAut.conj ψ).toMonoidHom ≤ R₁.subgroupOf A := by
    rintro _ ⟨⟨f, hfA⟩, ⟨_, ⟨g, rfl⟩, hgf⟩, rfl⟩
    have hf_conj : ψ.val * f * ψ.val⁻¹ = MulAut.conj τ (Equiv.mulLeft g) := by
      change MulAut.conj f_iso⁻¹ (Equiv.mulLeft g) = f at hgf
      rw [← hgf]
      simp [τ, ψ, MulAut.conj_apply, mul_assoc]
    have hmul_g : Equiv.mulLeft g = match g with
        | .r i => x₁ ^ i.val
        | .sr i => y₁ * x₁ ^ i.val := by
      rcases g with i | i
      · have hi : (.r i : G) = (.r 1 : G) ^ i.val := by simp
        change Group.mulLeftPermHom G (.r i) = (Group.mulLeftPermHom G (.r 1)) ^ i.val
        rw [hi, map_pow]
      · have hi : (.sr i : G) = .sr 0 * (.r 1 : G) ^ i.val := by simp
        change Group.mulLeftPermHom G (.sr i) =
          Group.mulLeftPermHom G (.sr 0) * (Group.mulLeftPermHom G (.r 1)) ^ i.val
        rw [hi, map_mul, map_pow]
    have hx₃R₁ : x₃ ∈ R₁ := by
      rw [← hk]
      exact R₁.zpow_mem hx₁R₁ k
    have hy₃R₁ : y₃ ∈ R₁ := hy₃_eq_mulLeft ▸ ⟨.sr a, rfl⟩
    change ψ.val * f * ψ.val⁻¹ ∈ R₁
    rw [hf_conj]
    rcases g with i | i <;> rw [hmul_g]
    · rw [map_pow]
      exact R₁.pow_mem hx₃R₁ i.val
    · rw [map_mul, map_pow]
      exact R₁.mul_mem hy₃R₁ (R₁.pow_mem hx₃R₁ i.val)
  apply Subgroup.eq_of_le_of_card_ge hle_R₁
  rw [Nat.card_congr (mulEquivSubgroupMap (MulAut.conj ψ) (R₂.subgroupOf A)).toEquiv.symm,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR₁A).toEquiv,
    Nat.card_congr (mulEquivSubgroupMap (MulAut.conj f_iso⁻¹) R₁).toEquiv.symm]

end DihedralOddPrime

/-! ### 3. Main Theorems: `DihedralGroup p` is DCI and CI for Every Prime `p` -/

section MainTheorems

/-- **Babai's Theorem on Prime-Order Dihedral DCI-Groups**: for every prime `p`, the dihedral
group `DihedralGroup p` of order `2 * p` is a DCI-group (Babai, *J. Combin. Theory Ser. B* 23
(1977), 192--197). -/
theorem isDCIGroup_of_prime {p : ℕ} (hp : p.Prime) :
    Group.IsDCIGroup (DihedralGroup p) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact isDCIGroup_two_base
  · have h3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact isDCIGroup_of_odd_prime hp h3

/-- For every prime `p`, the dihedral group `DihedralGroup p` is a CI-group. -/
theorem isCIGroup_of_prime {p : ℕ} (hp : p.Prime) :
    Group.IsCIGroup (DihedralGroup p) :=
  (isDCIGroup_of_prime hp).isCIGroup

end MainTheorems

end DihedralGroup
