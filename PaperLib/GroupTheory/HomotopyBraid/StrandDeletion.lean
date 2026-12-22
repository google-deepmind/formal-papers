module

public import PaperLib.GroupTheory.Braid.ArtinFaithfulness
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Pure-Braid Torsion-Freeness, Graff–Artin Representation, and General Strand Deletion

This module develops three foundational tools for braid and homotopy-braid groups:

1. **Torsion-freeness of pure braid groups (`isMulTorsionFree_pureSubgroup`)**: every pure
   braid group `TauCeti.BraidGroup.pureSubgroup n` is torsion-free (`IsMulTorsionFree`), proved
   by induction on `n` across the Markov–Artin combing isomorphism
   `TauCeti.BraidGroup.pureBraidCombingEquiv` and Mathlib's torsion-freeness of free groups.
2. **Mirror involution and the Graff–Artin representation (`mirrorAut`, `graffArtinRep`)**: the
   crossing-inverting automorphism `mirrorAut n : BraidGroup n ≃* BraidGroup n` (`σ_i ↦ σ_i⁻¹`)
   preserves `permHom n`, and composing with `artinRep n` yields `graffArtinRep n`, which sends
   `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}`, fixes `orderedGenProd n`, is injective,
   and conjugates each `x_k` to `x_{permHom n b k}`.
3. **General strand-deletion homomorphism (`strandStab`, `forgetStrand`, `projFree`)**: for any
   subset `S : Finset (Fin n)` of strands, the stabilizer `strandStab S ≤ BraidGroup n` admits a
   groupoid-cocycle strand-deletion homomorphism
   `forgetStrand S : strandStab S →* BraidGroup S.card` intertwining `graffArtinRep` with the
   free-group projection `projFree S` and restricting `permHom` along `S.orderEmbOfFin rfl`.

## Main declarations

- `TauCeti.BraidGroup.isMulTorsionFree_pureSubgroup`: torsion-freeness of `pureSubgroup n`.
- `TauCeti.BraidGroup.mirrorAut`, `TauCeti.BraidGroup.mirrorAut_sigma`,
  `TauCeti.BraidGroup.mirrorAut_involutive`, `TauCeti.BraidGroup.permHom_mirrorAut`:
  crossing-inverting automorphism of `BraidGroup n` and its permutation invariance.
- `TauCeti.BraidGroup.graffArtinRep`, `TauCeti.BraidGroup.graffArtinRep_sigma_strand`,
  `TauCeti.BraidGroup.graffArtinRep_sigma_strandSucc`,
  `TauCeti.BraidGroup.graffArtinRep_sigma_of_ne`, `TauCeti.BraidGroup.graffArtinRep_orderedGenProd`,
  `TauCeti.BraidGroup.graffArtinRep_injective`, `TauCeti.BraidGroup.exists_conj_graffArtinRep_of`:
  Graff–Artin free-group representation, monodromy invariance, faithfulness, and conjugacy.
- `TauCeti.BraidGroup.strandStab`, `TauCeti.BraidGroup.forgetStrand`,
  `TauCeti.BraidGroup.projFree`, `TauCeti.BraidGroup.projFree_graffArtinRep_forgetStrand`,
  `TauCeti.BraidGroup.permHom_forgetStrand`, `TauCeti.BraidGroup.forgetStrand_mem_pureSubgroup`,
  `TauCeti.BraidGroup.forgetStrand_three_zero_two_braid`: strand-stabilizer subgroup, general
  strand deletion, free-group intertwining, permutation restriction, and non-vacuity witness.

## References

* Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace TauCeti.BraidGroup

/-! ### 1. Torsion-Freeness of Pure Braid Groups -/

section PureBraidTorsionFree

private lemma isMulTorsionFree_semidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [IsMulTorsionFree N] [IsMulTorsionFree G] :
    IsMulTorsionFree (N ⋊[φ] G) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ hx ?_
  have hright : x.right = 1 := (SemidirectProduct.rightHom.isOfFinOrder hfin).eq_one'
  have hxinl : SemidirectProduct.inl (φ := φ) x.left = x := by ext <;> simp [hright]
  obtain ⟨k, hkpos, hxk⟩ := hfin.exists_pow_eq_one
  have hleft : x.left = 1 := IsOfFinOrder.eq_one' (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k, hkpos, SemidirectProduct.inl_injective (φ := φ) (by rw [map_pow, hxinl, hxk, map_one])⟩)
  ext <;> simp [hleft, hright]

/-- Every pure braid group `pureSubgroup n` is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_pureSubgroup (n : ℕ) : IsMulTorsionFree (pureSubgroup n) := by
  induction n with
  | zero =>
    have : Subsingleton (pureSubgroup 0) :=
      ⟨fun a b ↦ Subtype.ext ((eq_one_of_le_one (Nat.zero_le 1) a.val).trans
        (eq_one_of_le_one (Nat.zero_le 1) b.val).symm)⟩
    infer_instance
  | succ m ih =>
    have := ih
    have : IsMulTorsionFree (FreeGroup (Fin m) ⋊[pureArtinRep m] pureSubgroup m) :=
      isMulTorsionFree_semidirectProduct
    exact (pureBraidCombingEquiv m).symm.injective.isMulTorsionFree
      (pureBraidCombingEquiv m).symm.toMonoidHom

end PureBraidTorsionFree

/-! ### 2. Mirror Automorphism and Graff–Artin Representation -/

section MirrorAndGraffArtin

private def mirrorAutHom (n : ℕ) : BraidGroup n →* BraidGroup n :=
  lift (fun i ↦ (sigma i)⁻¹)
    (fun h ↦ by simpa only [mul_inv_rev] using congrArg Inv.inv (sigma_mul_sigma_comm h.symm))
    (fun h ↦ by simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv (sigma_braid h))

private lemma mirrorAutHom_apply_apply (n : ℕ) (b : BraidGroup n) :
    mirrorAutHom n (mirrorAutHom n b) = b := by
  have h : (mirrorAutHom n).comp (mirrorAutHom n) = MonoidHom.id (BraidGroup n) :=
    hom_ext fun i ↦ by simp [mirrorAutHom]
  exact DFunLike.congr_fun h b

/-- The crossing-inverting mirror automorphism of `BraidGroup n`, sending
`sigma i ↦ (sigma i)⁻¹`. -/
def mirrorAut (n : ℕ) : BraidGroup n ≃* BraidGroup n where
  toFun := mirrorAutHom n
  invFun := mirrorAutHom n
  left_inv := mirrorAutHom_apply_apply n
  right_inv := mirrorAutHom_apply_apply n
  map_mul' := map_mul (mirrorAutHom n)

/-- Defining equation for `mirrorAut` via `BraidGroup.lift`. -/
theorem mirrorAut_def (n : ℕ) (b : BraidGroup n) :
    mirrorAut n b =
      lift (fun i ↦ (sigma i)⁻¹)
        (fun h ↦ by simpa only [mul_inv_rev] using congrArg Inv.inv (sigma_mul_sigma_comm h.symm))
        (fun h ↦ by simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv (sigma_braid h))
        b :=
  (rfl)

/-- `mirrorAut n` sends each elementary crossing `sigma i` to `(sigma i)⁻¹`. -/
@[simp, grind =]
theorem mirrorAut_sigma {n : ℕ} (i : Fin (n - 1)) :
    mirrorAut n (sigma i) = (sigma i)⁻¹ := by
  rw [mirrorAut_def, lift_sigma]

/-- Applying `mirrorAut n` twice returns the original braid. -/
@[simp, grind =]
theorem mirrorAut_mirrorAut (n : ℕ) (b : BraidGroup n) :
    mirrorAut n (mirrorAut n b) = b :=
  mirrorAutHom_apply_apply n b

/-- The mirror automorphism `mirrorAut n` is an involution on `BraidGroup n`. -/
theorem mirrorAut_involutive (n : ℕ) : Function.Involutive (mirrorAut n) :=
  mirrorAut_mirrorAut n

/-- The inverse equivalence `(mirrorAut n).symm` equals `mirrorAut n`. -/
@[simp, grind =]
theorem mirrorAut_symm (n : ℕ) : (mirrorAut n).symm = mirrorAut n :=
  MulEquiv.ext fun _ ↦ (rfl)

/-- Mirroring crossings does not change the underlying strand permutation `permHom n`. -/
@[simp, grind =]
theorem permHom_mirrorAut (n : ℕ) (b : BraidGroup n) :
    permHom n (mirrorAut n b) = permHom n b := by
  have h : (permHom n).comp (mirrorAut n).toMonoidHom = permHom n :=
    hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, mirrorAut_sigma, map_inv,
        permHom_sigma]
      rw [inv_eq_iff_mul_eq_one, transposition_mul_self]
  exact DFunLike.congr_fun h b

/-- The Graff–Artin free-group representation `(artinRep n).comp (mirrorAut n).toMonoidHom` of
`BraidGroup n` in `MulAut (FreeGroup (Fin n))`, sending `sigma i` to
`x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ * x_i * x_{i+1}`. -/
def graffArtinRep (n : ℕ) : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  (artinRep n).comp (mirrorAut n).toMonoidHom

/-- Defining equation for `graffArtinRep n`. -/
theorem graffArtinRep_def (n : ℕ) :
    graffArtinRep n = (artinRep n).comp (mirrorAut n).toMonoidHom :=
  (rfl)

/-- Evaluating `graffArtinRep n` on `b` equals `artinRep n (mirrorAut n b)`. -/
theorem graffArtinRep_apply {n : ℕ} (b : BraidGroup n) :
    graffArtinRep n b = artinRep n (mirrorAut n b) :=
  (rfl)

/-- Under `graffArtinRep n`, `sigma i` maps `of (strand i)` to `of (strandSucc i)`. -/
@[grind =]
theorem graffArtinRep_sigma_strand {n : ℕ} (i : Fin (n - 1)) :
    graffArtinRep n (sigma i) (FreeGroup.of (strand i)) = FreeGroup.of (strandSucc i) := by
  rw [graffArtinRep_apply, mirrorAut_sigma, artinRep_inv_sigma_strand]

/-- Under `graffArtinRep n`, `sigma i` maps `of (strandSucc i)` to
`(of (strandSucc i))⁻¹ * of (strand i) * of (strandSucc i)`. -/
@[grind =]
theorem graffArtinRep_sigma_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    graffArtinRep n (sigma i) (FreeGroup.of (strandSucc i)) =
      (FreeGroup.of (strandSucc i))⁻¹ * FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) := by
  rw [graffArtinRep_apply, mirrorAut_sigma, artinRep_inv_sigma_strandSucc]

/-- Under `graffArtinRep n`, `sigma i` fixes `of k` whenever `k ≠ strand i` and
`k ≠ strandSucc i`. -/
@[grind =]
theorem graffArtinRep_sigma_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    graffArtinRep n (sigma i) (FreeGroup.of k) = FreeGroup.of k := by
  rw [graffArtinRep_apply, mirrorAut_sigma, artinRep_inv_sigma_of_ne i hk₁ hk₂]

/-- Every braid `b : BraidGroup n` fixes `orderedGenProd n` under `graffArtinRep n`. -/
@[simp, grind =]
theorem graffArtinRep_orderedGenProd (n : ℕ) (b : BraidGroup n) :
    graffArtinRep n b (orderedGenProd n) = orderedGenProd n :=
  artinRep_orderedGenProd n (mirrorAut n b)

/-- Faithfulness of `graffArtinRep n` for every `n : ℕ`. -/
theorem graffArtinRep_injective (n : ℕ) : Function.Injective (graffArtinRep n) :=
  (artinRep_injective n).comp (mirrorAut n).injective

/-- Under `graffArtinRep n`, every braid `b` maps each basis generator `of i` to a conjugate of
`of (permHom n b i)`. -/
theorem exists_conj_graffArtinRep_of {n : ℕ} (b : BraidGroup n) (i : Fin n) :
    ∃ w : FreeGroup (Fin n),
      graffArtinRep n b (FreeGroup.of i) = w * FreeGroup.of (permHom n b i) * w⁻¹ := by
  simpa only [graffArtinRep_apply, permHom_mirrorAut] using
    exists_conj_artinRep_of n (mirrorAut n b) i

end MirrorAndGraffArtin

/-! ### 3. Strand Stabilizers, Cocycle Representation, and Strand Deletion -/

section StrandDeletion

/-- The subgroup of `BraidGroup n` consisting of braids whose underlying permutation stabilizes
the strand subset `S : Finset (Fin n)` setwise. -/
def strandStab {n : ℕ} (S : Finset (Fin n)) : Subgroup (BraidGroup n) where
  carrier := {b | ∀ i, i ∈ S ↔ permHom n b i ∈ S}
  one_mem' i := by simp
  mul_mem' {a b} ha hb i := by
    rw [map_mul, Equiv.Perm.mul_apply, ← ha, ← hb]
  inv_mem' {a} ha i := by
    rw [map_inv]
    have h := ha ((permHom n a)⁻¹ i)
    have hinv : permHom n a ((permHom n a)⁻¹ i) = i := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hinv] at h
    exact h.symm

/-- Membership in `strandStab S` is equivalence of `i ∈ S` with `permHom n b i ∈ S`. -/
@[simp, grind =]
theorem mem_strandStab_iff {n : ℕ} {S : Finset (Fin n)} {b : BraidGroup n} :
    b ∈ strandStab S ↔ ∀ i, i ∈ S ↔ permHom n b i ∈ S :=
  Iff.rfl

/-- Equivalence of `b ∈ strandStab S` with setwise invariance
`S.map (permHom n b).toEmbedding = S`. -/
theorem mem_strandStab_iff_map {n : ℕ} {S : Finset (Fin n)} {b : BraidGroup n} :
    b ∈ strandStab S ↔ S.map (permHom n b).toEmbedding = S := by
  rw [mem_strandStab_iff]
  refine ⟨fun h ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp), fun h i ↦ ⟨fun hi ↦ ?_,
    fun hi ↦ ?_⟩⟩
  · rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (h i).mp hi
  · rw [← h]; exact Finset.mem_map_of_mem _ hi
  · rw [← h] at hi; rcases Finset.mem_map.mp hi with ⟨j, hj, hji⟩
    exact (permHom n b).injective hji ▸ hj

/-- Every pure braid stabilizes every strand subset `S`. -/
theorem pureSubgroup_le_strandStab {n : ℕ} (S : Finset (Fin n)) :
    pureSubgroup n ≤ strandStab S := by
  intro b hb i
  rw [mem_pureSubgroup.mp hb, Equiv.Perm.one_apply]

private abbrev StrandSubset (n p : ℕ) := { A : Finset (Fin n) // A.card = p }

@[ext]
private structure StrandCocycle (n p : ℕ) where
  cocycle : StrandSubset n p → BraidGroup p
  perm : Equiv.Perm (StrandSubset n p)

private instance (n p : ℕ) : Mul (StrandCocycle n p) where
  mul x y := ⟨fun A ↦ x.cocycle (y.perm A) * y.cocycle A, x.perm * y.perm⟩

private instance (n p : ℕ) : One (StrandCocycle n p) where
  one := ⟨fun _ ↦ 1, 1⟩

private instance (n p : ℕ) : Inv (StrandCocycle n p) where
  inv x := ⟨fun A ↦ (x.cocycle (x.perm⁻¹ A))⁻¹, x.perm⁻¹⟩

private instance (n p : ℕ) : Group (StrandCocycle n p) where
  mul_assoc x y z := StrandCocycle.ext (funext fun A ↦ by
    change x.cocycle (y.perm (z.perm A)) * y.cocycle (z.perm A) * z.cocycle A =
      x.cocycle ((y.perm * z.perm) A) * (y.cocycle (z.perm A) * z.cocycle A)
    rw [Equiv.Perm.mul_apply, mul_assoc]) (mul_assoc x.perm y.perm z.perm)
  one_mul x := StrandCocycle.ext
    (funext fun A ↦ by change 1 * x.cocycle A = x.cocycle A; rw [one_mul]) (one_mul x.perm)
  mul_one x := StrandCocycle.ext (funext fun A ↦ by
    change x.cocycle ((1 : Equiv.Perm (StrandSubset n p)) A) * 1 = x.cocycle A
    rw [Equiv.Perm.one_apply, mul_one]) (mul_one x.perm)
  inv_mul_cancel x := StrandCocycle.ext (funext fun A ↦ by
    change (x.cocycle (x.perm⁻¹ (x.perm A)))⁻¹ * x.cocycle A = 1
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, inv_mul_cancel])
    (inv_mul_cancel x.perm)

private def rankIn {n : ℕ} (A : Finset (Fin n)) (x : Fin n) : ℕ :=
  (A.filter (· < x)).card

private lemma rankIn_lt_card_of_mem {n : ℕ} {A : Finset (Fin n)} {x : Fin n} (hx : x ∈ A) :
    rankIn A x < A.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hx' : x ∈ A.filter (· < x) := heq.symm ▸ hx
  exact (lt_irrefl x) (Finset.mem_filter.mp hx').2

private lemma rankIn_strandSucc {n : ℕ} (A : Finset (Fin n)) (i : Fin (n - 1))
    (hi₁ : strand i ∈ A) :
    rankIn A (strandSucc i) = rankIn A (strand i) + 1 := by
  have hfilter : A.filter (· < strandSucc i) = insert (strand i) (A.filter (· < strand i)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, val_strandSucc]
    constructor
    · rintro ⟨hyA, hylt⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hylt) with h | h
      · exact Or.inl (Fin.ext (h.trans (val_strand i).symm))
      · exact Or.inr ⟨hyA, by simpa only [val_strand] using h⟩
    · rintro (rfl | ⟨hyA, hylt⟩)
      · exact ⟨hi₁, by simp only [val_strand]; omega⟩
      · exact ⟨hyA, by simp only [val_strand] at hylt; omega⟩
  have hnot : strand i ∉ A.filter (· < strand i) := by
    simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  rw [rankIn, hfilter, Finset.card_insert_of_notMem hnot, rankIn]

private lemma rankIn_strand_lt_sub_one {n p : ℕ} (A : StrandSubset n p) (i : Fin (n - 1))
    (hi₁ : strand i ∈ A.val) (hi₂ : strandSucc i ∈ A.val) :
    rankIn A.val (strand i) < p - 1 := by
  have h1 := rankIn_strandSucc A.val i hi₁
  have h2 := rankIn_lt_card_of_mem hi₂
  omega

private lemma rankIn_mono {n : ℕ} {A : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ A) (hxy : x < y) : rankIn A x < rankIn A y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  · intro heq
    have hx' : x ∈ A.filter (· < x) := heq.symm ▸ Finset.mem_filter.mpr ⟨hx, hxy⟩
    exact (lt_irrefl x) (Finset.mem_filter.mp hx').2

private lemma transposition_lt_iff_of_ne {n : ℕ} (j : Fin (n - 1)) {x : Fin n}
    (hx₁ : x ≠ strand j) (hx₂ : x ≠ strandSucc j) (y : Fin n) :
    transposition j y < x ↔ y < x := by
  rw [Fin.lt_def, Fin.lt_def, val_transposition_apply]
  have hv₁ : (x : ℕ) ≠ j := fun h ↦ hx₁ (Fin.ext (h.trans (val_strand j).symm))
  have hv₂ : (x : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hx₂ (Fin.ext (h.trans (val_strandSucc j).symm))
  split_ifs <;> omega

private lemma rankIn_map_transposition_of_ne {n : ℕ} (A : Finset (Fin n)) (j : Fin (n - 1))
    {x : Fin n} (hx₁ : x ≠ strand j) (hx₂ : x ≠ strandSucc j) :
    rankIn (A.map (transposition j).toEmbedding) x = rankIn A x := by
  have hfilter : (A.map (transposition j).toEmbedding).filter (· < x) =
      (A.filter (· < x)).map (transposition j).toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, hyA, rfl⟩, hyx⟩
      exact ⟨y, ⟨hyA, (transposition_lt_iff_of_ne j hx₁ hx₂ y).mp hyx⟩, rfl⟩
    · rintro ⟨y, ⟨hyA, hyx⟩, rfl⟩
      exact ⟨⟨y, hyA, rfl⟩, (transposition_lt_iff_of_ne j hx₁ hx₂ y).mpr hyx⟩
  rw [rankIn, hfilter, Finset.card_map, rankIn]

private lemma rankIn_map_transposition_strandSucc {n : ℕ} (A : Finset (Fin n)) (i : Fin (n - 1))
    (hi : strandSucc i ∉ A) :
    rankIn (A.map (transposition i).toEmbedding) (strandSucc i) = rankIn A (strand i) := by
  have hfilter : (A.map (transposition i).toEmbedding).filter (· < strandSucc i) =
      (A.filter (· < strand i)).map (transposition i).toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, hyA, rfl⟩, hylt⟩
      have hne₂ : y ≠ strandSucc i := fun h ↦ hi (h ▸ hyA)
      have hne₁ : y ≠ strand i := fun h ↦ by
        subst h; rw [transposition_apply_strand] at hylt; exact lt_irrefl _ hylt
      rw [Fin.lt_def, val_transposition_apply] at hylt
      have hv₁ : (y : ℕ) ≠ i := fun h ↦ hne₁ (Fin.ext (h.trans (val_strand i).symm))
      have hv₂ : (y : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hne₂ (Fin.ext (h.trans (val_strandSucc i).symm))
      have hss := val_strandSucc i
      refine ⟨y, ⟨hyA, ?_⟩, rfl⟩
      rw [Fin.lt_def, val_strand]; split_ifs at hylt <;> omega
    · rintro ⟨y, ⟨hyA, hylt⟩, rfl⟩
      refine ⟨⟨y, hyA, rfl⟩, ?_⟩
      rw [Fin.lt_def, val_transposition_apply, val_strandSucc]
      rw [Fin.lt_def, val_strand] at hylt
      split_ifs <;> omega
  rw [rankIn, hfilter, Finset.card_map, rankIn]

private lemma rankIn_map_transposition_strand {n : ℕ} (A : Finset (Fin n)) (i : Fin (n - 1))
    (hi : strand i ∉ A) :
    rankIn (A.map (transposition i).toEmbedding) (strand i) = rankIn A (strandSucc i) := by
  have hfilter : (A.map (transposition i).toEmbedding).filter (· < strand i) =
      (A.filter (· < strandSucc i)).map (transposition i).toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, hyA, rfl⟩, hylt⟩
      have hne₁ : y ≠ strand i := fun h ↦ hi (h ▸ hyA)
      have hne₂ : y ≠ strandSucc i := fun h ↦ by
        subst h; rw [transposition_apply_strandSucc] at hylt; exact lt_irrefl _ hylt
      rw [Fin.lt_def, val_transposition_apply] at hylt
      have hv₁ : (y : ℕ) ≠ i := fun h ↦ hne₁ (Fin.ext (h.trans (val_strand i).symm))
      have hv₂ : (y : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hne₂ (Fin.ext (h.trans (val_strandSucc i).symm))
      have hs := val_strand i
      refine ⟨y, ⟨hyA, ?_⟩, rfl⟩
      rw [Fin.lt_def, val_strandSucc]; split_ifs at hylt <;> omega
    · rintro ⟨y, ⟨hyA, hylt⟩, rfl⟩
      refine ⟨⟨y, hyA, rfl⟩, ?_⟩
      have hne₁ : y ≠ strand i := fun h ↦ hi (h ▸ hyA)
      have hv₁ : (y : ℕ) ≠ i := fun h ↦ hne₁ (Fin.ext (h.trans (val_strand i).symm))
      rw [Fin.lt_def, val_transposition_apply, val_strand]
      rw [Fin.lt_def, val_strandSucc] at hylt
      split_ifs <;> omega
  rw [rankIn, hfilter, Finset.card_map, rankIn]

private lemma map_transposition_map {n : ℕ} (A : Finset (Fin n)) (i : Fin (n - 1)) :
    (A.map (transposition i).toEmbedding).map (transposition i).toEmbedding = A := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply] using hz
  · intro hx
    exact ⟨transposition i x, ⟨x, hx, rfl⟩, by
      rw [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply]⟩

private def swapSubset {n p : ℕ} (i : Fin (n - 1)) : Equiv.Perm (StrandSubset n p) where
  toFun A := ⟨A.val.map (transposition i).toEmbedding, by simp [A.property]⟩
  invFun A := ⟨A.val.map (transposition i).toEmbedding, by simp [A.property]⟩
  left_inv A := Subtype.ext (map_transposition_map A.val i)
  right_inv A := Subtype.ext (map_transposition_map A.val i)

@[simp]
private lemma mem_swapSubset_iff {n p : ℕ} (i : Fin (n - 1)) (A : StrandSubset n p) (x : Fin n) :
    x ∈ (swapSubset i A).val ↔ transposition i x ∈ A.val := by
  simp only [swapSubset, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨y, hyA, hyx⟩ ↦ by
    subst hyx; simpa only [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply]
      using hyA,
    fun h ↦ ⟨transposition i x, h, by
      rw [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply]⟩⟩

private lemma swapSubset_eq_self {n p : ℕ} (i : Fin (n - 1)) (A : StrandSubset n p)
    (h : strand i ∈ A.val ↔ strandSucc i ∈ A.val) : swapSubset i A = A := by
  ext y
  rw [mem_swapSubset_iff]
  by_cases hy1 : y = strand i
  · subst hy1; rw [transposition_apply_strand, h]
  · by_cases hy2 : y = strandSucc i
    · subst hy2; rw [transposition_apply_strandSucc, h]
    · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hy1 hy2]

private def cocycleGen {n p : ℕ} (i : Fin (n - 1)) (A : StrandSubset n p) : BraidGroup p :=
  if h : strand i ∈ A.val ∧ strandSucc i ∈ A.val then
    sigma ⟨rankIn A.val (strand i), rankIn_strand_lt_sub_one A i h.1 h.2⟩
  else
    1

private lemma cocycleGen_eq_sigma {n p : ℕ} {i : Fin (n - 1)} {A : StrandSubset n p}
    (h₁ : strand i ∈ A.val) (h₂ : strandSucc i ∈ A.val) :
    cocycleGen i A = sigma ⟨rankIn A.val (strand i), rankIn_strand_lt_sub_one A i h₁ h₂⟩ := by
  simp [cocycleGen, h₁, h₂]

private lemma cocycleGen_eq_one {n p : ℕ} {i : Fin (n - 1)} {A : StrandSubset n p}
    (h : ¬ (strand i ∈ A.val ∧ strandSucc i ∈ A.val)) :
    cocycleGen i A = 1 := by
  simp [cocycleGen, h]

private def strandCocycleGen {n p : ℕ} (i : Fin (n - 1)) : StrandCocycle n p :=
  ⟨cocycleGen i, swapSubset i⟩

private lemma cocycleGen_swapSubset_of_disjoint {n p : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (A : StrandSubset n p) :
    cocycleGen i (swapSubset j A) = cocycleGen i A := by
  have hi₁ : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hi₂ : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have his₁ : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have his₂ : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hmem₁ : strand i ∈ (swapSubset j A).val ↔ strand i ∈ A.val := by
    rw [mem_swapSubset_iff, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hi₁ hi₂]
  have hmem₂ : strandSucc i ∈ (swapSubset j A).val ↔ strandSucc i ∈ A.val := by
    rw [mem_swapSubset_iff, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne his₁ his₂]
  simp only [cocycleGen, hmem₁, hmem₂]
  split_ifs with hmem
  · exact congrArg sigma (Fin.ext (rankIn_map_transposition_of_ne A.val j hi₁ hi₂))
  · rfl

private lemma strandCocycleGen_comm_of_add_two_le {n p : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j) :
    strandCocycleGen (p := p) i * strandCocycleGen j =
      strandCocycleGen j * strandCocycleGen i := by
  have hdisj : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := Or.inl hij
  refine StrandCocycle.ext (funext fun A ↦ ?_)
    (Equiv.ext fun B ↦ Subtype.ext (Finset.ext fun x ↦ ?_))
  · change cocycleGen i (swapSubset j A) * cocycleGen j A =
      cocycleGen j (swapSubset i A) * cocycleGen i A
    rw [cocycleGen_swapSubset_of_disjoint hdisj A, cocycleGen_swapSubset_of_disjoint hdisj.symm A]
    simp only [cocycleGen]
    split_ifs with h₁ h₂ h₂
    · refine sigma_mul_sigma_comm (Or.inl ?_)
      have h1 := rankIn_strandSucc A.val i h₁.1
      have h2 := rankIn_mono h₁.2 (show strandSucc i < strand j by
        rw [Fin.lt_def, val_strandSucc, val_strand]; omega)
      simp only; omega
    · rw [mul_one, one_mul]
    · rw [one_mul, mul_one]
    · rfl
  · change x ∈ (swapSubset i (swapSubset j B)).val ↔ x ∈ (swapSubset j (swapSubset i B)).val
    simp only [mem_swapSubset_iff]
    have h1 := DFunLike.congr_fun (transposition_mul_transposition_comm hdisj) x
    simp only [Equiv.Perm.mul_apply] at h1
    exact iff_of_eq (congrArg (· ∈ B.val) h1.symm)

private lemma strandCocycleGen_comm {n p : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    strandCocycleGen (p := p) i * strandCocycleGen j =
      strandCocycleGen j * strandCocycleGen i :=
  h.elim strandCocycleGen_comm_of_add_two_le fun hji ↦
    (strandCocycleGen_comm_of_add_two_le hji).symm

private lemma strandCocycleGen_braid_of_succ {n p : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    strandCocycleGen (p := p) i * strandCocycleGen j * strandCocycleGen i =
      strandCocycleGen j * strandCocycleGen i * strandCocycleGen j := by
  have hs : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hac : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hca : strandSucc j ≠ strand i := hac.symm
  have hcb : strandSucc j ≠ strandSucc i :=
    (strandSucc_ne_strandSucc (Fin.ne_of_val_ne (by omega))).symm
  have hab : strand i ≠ strand j := hs ▸ strand_ne_strandSucc i
  have hsw_i (B : StrandSubset n p) :
      (strand i ∈ (swapSubset i B).val ↔ strandSucc i ∈ B.val) ∧
      (strandSucc i ∈ (swapSubset i B).val ↔ strand i ∈ B.val) ∧
      (strandSucc j ∈ (swapSubset i B).val ↔ strandSucc j ∈ B.val) := by
    simp only [mem_swapSubset_iff, transposition_eq_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb, and_self]
  have hsw_j (B : StrandSubset n p) :
      (strand i ∈ (swapSubset j B).val ↔ strand i ∈ B.val) ∧
      (strandSucc i ∈ (swapSubset j B).val ↔ strandSucc j ∈ B.val) ∧
      (strandSucc j ∈ (swapSubset j B).val ↔ strandSucc i ∈ B.val) := by
    simp only [mem_swapSubset_iff, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hab hac,
      ← hs, Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]
  refine StrandCocycle.ext (funext fun A ↦ ?_)
    (Equiv.ext fun B ↦ Subtype.ext (Finset.ext fun x ↦ ?_))
  · change cocycleGen i (swapSubset j (swapSubset i A)) * cocycleGen j (swapSubset i A) *
        cocycleGen i A =
      cocycleGen j (swapSubset i (swapSubset j A)) * cocycleGen i (swapSubset j A) *
        cocycleGen j A
    by_cases ha : strand i ∈ A.val <;> by_cases hb : strandSucc i ∈ A.val <;>
      by_cases hc : strandSucc j ∈ A.val
    · have hAi := swapSubset_eq_self i A (iff_of_true ha hb)
      have hAj := swapSubset_eq_self j A (iff_of_true (hs ▸ hb) hc)
      rw [hAi, hAj, hAi, cocycleGen_eq_sigma ha hb, cocycleGen_eq_sigma (hs ▸ hb) hc]
      exact sigma_braid (Or.inl (by
        change rankIn A.val (strand i) + 1 = rankIn A.val (strand j)
        rw [hs, rankIn_strandSucc A.val i ha]))
    · have hb1' : strandSucc i ∉ (swapSubset j A).val := (hsw_j A).2.1.not.mpr hc
      have hb2' : strandSucc i ∈ (swapSubset i (swapSubset j A)).val :=
        (hsw_i _).2.1.mpr ((hsw_j A).1.mpr ha)
      have hc2' : strandSucc j ∈ (swapSubset i (swapSubset j A)).val :=
        (hsw_i _).2.2.mpr ((hsw_j A).2.2.mpr hb)
      rw [cocycleGen_eq_sigma ha hb, cocycleGen_eq_one (fun h ↦ ((hsw_i A).2.2.mp h.2 |> hc)),
        cocycleGen_eq_one (fun h ↦ ((hsw_i A).2.2.mp ((hsw_j _).2.1.mp h.2) |> hc)),
        cocycleGen_eq_one (fun h ↦ hc h.2), cocycleGen_eq_one (fun h ↦ hb1' h.2),
        cocycleGen_eq_sigma (hs ▸ hb2') hc2', one_mul, one_mul, mul_one, mul_one]
      congr 1; simp only [Fin.ext_iff, hs]
      rw [swapSubset, Equiv.coe_fn_mk, rankIn_map_transposition_strandSucc _ i hb1',
        swapSubset, Equiv.coe_fn_mk, rankIn_map_transposition_of_ne A.val j hab hac]
    · have hb1 : strandSucc i ∈ (swapSubset i A).val := (hsw_i A).2.1.mpr ha
      have hc1 : strandSucc j ∈ (swapSubset i A).val := (hsw_i A).2.2.mpr hc
      have ha1' : strand i ∈ (swapSubset j A).val := (hsw_j A).1.mpr ha
      have hb1' : strandSucc i ∈ (swapSubset j A).val := (hsw_j A).2.1.mpr hc
      have ha2 : strand i ∉ (swapSubset j (swapSubset i A)).val := by
        rw [(hsw_j _).1, (hsw_i A).1]; exact hb
      rw [cocycleGen_eq_one (fun h ↦ hb h.2), cocycleGen_eq_sigma (hs ▸ hb1) hc1,
        cocycleGen_eq_one (fun h ↦ ha2 h.1), cocycleGen_eq_one (fun h ↦ hb (hs ▸ h.1)),
        cocycleGen_eq_sigma ha1' hb1',
        cocycleGen_eq_one (fun h ↦ ((hsw_j A).2.2.mp ((hsw_i _).2.2.mp h.2) |> hb)),
        one_mul, mul_one, one_mul, mul_one]
      congr 1; simp only [Fin.ext_iff, hs]
      rw [swapSubset, Equiv.coe_fn_mk, rankIn_map_transposition_strandSucc A.val i hb,
        swapSubset, Equiv.coe_fn_mk, rankIn_map_transposition_of_ne A.val j hab hac]
    · simp only [cocycleGen, hs, hsw_i, hsw_j, ha, hb, hc, and_false, ↓reduceDIte, mul_one]
    · have ha2 : strand i ∈ (swapSubset j (swapSubset i A)).val :=
        (hsw_j _).1.mpr ((hsw_i A).1.mpr hb)
      have hb2 : strandSucc i ∈ (swapSubset j (swapSubset i A)).val :=
        (hsw_j _).2.1.mpr ((hsw_i A).2.2.mpr hc)
      rw [cocycleGen_eq_one (fun h ↦ ha h.1),
        cocycleGen_eq_one (fun h ↦ ((hsw_i A).2.1.mp (hs ▸ h.1) |> ha)),
        cocycleGen_eq_sigma ha2 hb2, cocycleGen_eq_sigma (hs ▸ hb) hc,
        cocycleGen_eq_one (fun h ↦ ((hsw_j A).1.mp h.1 |> ha)),
        cocycleGen_eq_one (fun h ↦ ((hsw_j A).1.mp ((hsw_i _).2.1.mp (hs ▸ h.1)) |> ha)),
        mul_one, mul_one, one_mul, one_mul]
      congr 1; simp only [Fin.ext_iff, hs]
      rw [swapSubset, Equiv.coe_fn_mk, rankIn_map_transposition_of_ne _ j hab hac,
        swapSubset, Equiv.coe_fn_mk, rankIn_map_transposition_strand A.val i ha]
    · simp only [cocycleGen, hs, hsw_i, hsw_j, ha, hb, hc, and_false, false_and, ↓reduceDIte,
        mul_one]
    · simp only [cocycleGen, hs, hsw_i, hsw_j, ha, hb, hc, and_false, false_and, ↓reduceDIte,
        mul_one]
    · simp only [cocycleGen, hs, hsw_i, hsw_j, ha, hb, hc, and_false, ↓reduceDIte, mul_one]
  · change x ∈ (swapSubset i (swapSubset j (swapSubset i B))).val ↔
      x ∈ (swapSubset j (swapSubset i (swapSubset j B))).val
    simp only [mem_swapSubset_iff]
    have h1 := DFunLike.congr_fun (transposition_braid (Or.inl hij)) x
    simp only [Equiv.Perm.mul_apply] at h1
    exact iff_of_eq (congrArg (· ∈ B.val) h1)

private lemma strandCocycleGen_braid {n p : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    strandCocycleGen (p := p) i * strandCocycleGen j * strandCocycleGen i =
      strandCocycleGen j * strandCocycleGen i * strandCocycleGen j := by
  rcases h with hij | hji
  · exact strandCocycleGen_braid_of_succ hij
  · exact (strandCocycleGen_braid_of_succ hji).symm

private def strandCocycleHom (n p : ℕ) : BraidGroup n →* StrandCocycle n p :=
  lift strandCocycleGen (fun h ↦ strandCocycleGen_comm h) (fun h ↦ strandCocycleGen_braid h)

private lemma strandCocycleHom_perm_val {n p : ℕ} (b : BraidGroup n) (A : StrandSubset n p) :
    ((strandCocycleHom n p b).perm A).val = A.val.map (permHom n b).toEmbedding := by
  induction b using sigma_induction_on generalizing A with
  | sigma i => rw [strandCocycleHom, lift_sigma, permHom_sigma]; rfl
  | one =>
    simp only [map_one]
    change A.val = A.val.map (1 : Equiv.Perm (Fin n)).toEmbedding
    ext k; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul]
    change ((strandCocycleHom n p x).perm ((strandCocycleHom n p y).perm A)).val = _
    rw [ihx, ihy, Finset.map_map]; rfl
  | inv x ihx =>
    have h := ihx ((strandCocycleHom n p x⁻¹).perm A)
    have h1 := congrArg StrandCocycle.perm (map_mul (strandCocycleHom n p) x x⁻¹)
    rw [mul_inv_cancel, map_one] at h1
    have hperm : (strandCocycleHom n p x).perm ((strandCocycleHom n p x⁻¹).perm A) = A := by
      have h2 := congrFun (congrArg DFunLike.coe h1.symm) A
      change ((strandCocycleHom n p x * strandCocycleHom n p x⁻¹).perm) A =
        ((1 : StrandCocycle n p).perm) A at h2
      exact h2
    rw [hperm] at h
    ext k; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hk
      have hk' := Finset.mem_map_of_mem (permHom n x).toEmbedding hk
      rw [← h] at hk'
      exact ⟨permHom n x k, hk', by
        rw [map_inv, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : permHom n x (permHom n x⁻¹ y) ∈ A.val := by
        rw [map_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]; exact hy
      rw [h] at hy'
      rcases Finset.mem_map.mp hy' with ⟨z, hz, hzx⟩
      exact (permHom n x).injective hzx ▸ hz

private lemma strandCocycleHom_perm_stab {n : ℕ} {S : Finset (Fin n)} (b : strandStab S) :
    (strandCocycleHom n S.card b.val).perm ⟨S, rfl⟩ = ⟨S, rfl⟩ :=
  Subtype.ext (by rw [strandCocycleHom_perm_val, mem_strandStab_iff_map.mp b.property])

/-- The general strand-deletion homomorphism `forgetStrand S : strandStab S →* BraidGroup S.card`
forgetting all strands outside `S : Finset (Fin n)`. -/
def forgetStrand {n : ℕ} (S : Finset (Fin n)) : strandStab S →* BraidGroup S.card where
  toFun b := (strandCocycleHom n S.card b.val).cocycle ⟨S, rfl⟩
  map_one' := by
    change (strandCocycleHom n S.card 1).cocycle ⟨S, rfl⟩ = 1
    rw [map_one]; rfl
  map_mul' a b := by
    change (strandCocycleHom n S.card (a.val * b.val)).cocycle ⟨S, rfl⟩ = _
    rw [map_mul]
    change (strandCocycleHom n S.card a.val).cocycle
        ((strandCocycleHom n S.card b.val).perm ⟨S, rfl⟩) *
        (strandCocycleHom n S.card b.val).cocycle ⟨S, rfl⟩ = _
    rw [strandCocycleHom_perm_stab b]

private lemma forgetStrand_def {n : ℕ} (S : Finset (Fin n)) (b : strandStab S) :
    forgetStrand S b = (strandCocycleHom n S.card b.val).cocycle ⟨S, rfl⟩ :=
  (rfl)

end StrandDeletion

/-! ### 4. Free-Group Projection and Intertwining Theorems -/

section FreeGroupIntertwining

/-- The strand-forgetting homomorphism `projFree S : FreeGroup (Fin n) →* FreeGroup (Fin S.card)`
retaining the generators in `S` in order and killing all generators outside `S`. -/
def projFree {n : ℕ} (S : Finset (Fin n)) : FreeGroup (Fin n) →* FreeGroup (Fin S.card) :=
  FreeGroup.lift fun k ↦
    if hk : k ∈ S then FreeGroup.of ((S.orderIsoOfFin rfl).symm ⟨k, hk⟩) else 1

/-- Defining equation for `projFree S` via `FreeGroup.lift`. -/
theorem projFree_def {n : ℕ} (S : Finset (Fin n)) :
    projFree S =
      FreeGroup.lift (fun k ↦
        if hk : k ∈ S then FreeGroup.of ((S.orderIsoOfFin rfl).symm ⟨k, hk⟩) else 1) :=
  (rfl)

/-- Evaluating `projFree S` on a retained generator `of k` (`k ∈ S`) yields its order-ranked
generator in `FreeGroup (Fin S.card)`. -/
@[simp, grind =]
theorem projFree_of_mem {n : ℕ} (S : Finset (Fin n)) {k : Fin n} (hk : k ∈ S) :
    projFree S (FreeGroup.of k) = FreeGroup.of ((S.orderIsoOfFin rfl).symm ⟨k, hk⟩) := by
  simp [projFree_def, hk]

/-- Evaluating `projFree S` on a deleted generator `of k` (`k ∉ S`) yields `1`. -/
@[simp, grind =]
theorem projFree_of_notMem {n : ℕ} (S : Finset (Fin n)) {k : Fin n} (hk : k ∉ S) :
    projFree S (FreeGroup.of k) = 1 := by
  simp [projFree_def, hk]

private lemma rankIn_eq_val_orderIsoOfFin_symm {n p : ℕ} {A : Finset (Fin n)}
    (hA : A.card = p) {x : Fin n} (hx : x ∈ A) :
    rankIn A x = ((A.orderIsoOfFin hA).symm ⟨x, hx⟩ : ℕ) := by
  set e := A.orderIsoOfFin hA
  set r := e.symm ⟨x, hx⟩
  have hfilter : A.filter (· < x) =
      (Finset.Iio r).map (A.orderEmbOfFin hA).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hyA, hyx⟩
      refine ⟨e.symm ⟨y, hyA⟩, e.symm.lt_iff_lt.mpr hyx, ?_⟩
      rw [← Finset.coe_orderIsoOfFin_apply A hA]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyA⟩)
    · rintro ⟨q, hqr, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem A hA q, ?_⟩
      rw [← Finset.coe_orderIsoOfFin_apply A hA]
      have hval : (e r : Fin n) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      exact hval ▸ Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hqr)
  rw [rankIn, hfilter, Finset.card_map, Fin.card_Iio]

private def projSubset {n p : ℕ} (A : StrandSubset n p) :
    FreeGroup (Fin n) →* FreeGroup (Fin p) :=
  FreeGroup.lift fun k ↦
    if hk : k ∈ A.val then FreeGroup.of ((A.val.orderIsoOfFin A.property).symm ⟨k, hk⟩) else 1

@[simp]
private lemma projSubset_of_mem {n p : ℕ} (A : StrandSubset n p) {k : Fin n} (hk : k ∈ A.val) :
    projSubset A (FreeGroup.of k) =
        FreeGroup.of ((A.val.orderIsoOfFin A.property).symm ⟨k, hk⟩) := by
  simp [projSubset, hk]

@[simp]
private lemma projSubset_of_notMem {n p : ℕ} (A : StrandSubset n p) {k : Fin n} (hk : k ∉ A.val) :
    projSubset A (FreeGroup.of k) = 1 := by
  simp [projSubset, hk]

private lemma projSubset_eq_projFree {n : ℕ} (S : Finset (Fin n)) :
    projSubset ⟨S, rfl⟩ = projFree S :=
  rfl

private lemma projSubset_swapSubset_of_ne {n p : ℕ} (i : Fin (n - 1)) (A : StrandSubset n p)
    {k : Fin n} (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    projSubset (swapSubset i A) (FreeGroup.of k) = projSubset A (FreeGroup.of k) := by
  have hk_iff : k ∈ (swapSubset i A).val ↔ k ∈ A.val := by
    rw [mem_swapSubset_iff, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk₁ hk₂]
  by_cases hkA : k ∈ A.val
  · have hkB := hk_iff.mpr hkA
    rw [projSubset_of_mem _ hkB, projSubset_of_mem A hkA]
    congr 1; apply Fin.ext
    rw [← rankIn_eq_val_orderIsoOfFin_symm (swapSubset i A).property hkB,
      ← rankIn_eq_val_orderIsoOfFin_symm A.property hkA]
    exact rankIn_map_transposition_of_ne A.val i hk₁ hk₂
  · rw [projSubset_of_notMem _ (mt hk_iff.mp hkA), projSubset_of_notMem A hkA]

private lemma projSubset_graffArtinRep_sigma {n p : ℕ} (i : Fin (n - 1))
    (A : StrandSubset n p) (k : Fin n) :
    projSubset (swapSubset i A) (graffArtinRep n (sigma i) (FreeGroup.of k)) =
      graffArtinRep p (cocycleGen i A) (projSubset A (FreeGroup.of k)) := by
  by_cases ha : strand i ∈ A.val <;> by_cases hb : strandSucc i ∈ A.val
  · set r : Fin (p - 1) := ⟨rankIn A.val (strand i), rankIn_strand_lt_sub_one A i ha hb⟩
    have hr1 : (A.val.orderIsoOfFin A.property).symm ⟨strand i, ha⟩ = strand r :=
      Fin.ext (by rw [← rankIn_eq_val_orderIsoOfFin_symm A.property ha, val_strand])
    have hr2 : (A.val.orderIsoOfFin A.property).symm ⟨strandSucc i, hb⟩ = strandSucc r :=
      Fin.ext (by
        rw [← rankIn_eq_val_orderIsoOfFin_symm A.property hb, rankIn_strandSucc A.val i ha,
            val_strandSucc])
    rw [swapSubset_eq_self i A (iff_of_true ha hb), cocycleGen_eq_sigma ha hb]
    by_cases hk1 : k = strand i
    · subst hk1
      rw [graffArtinRep_sigma_strand, projSubset_of_mem A ha, projSubset_of_mem A hb, hr1, hr2,
        graffArtinRep_sigma_strand]
    · by_cases hk2 : k = strandSucc i
      · subst hk2
        rw [graffArtinRep_sigma_strandSucc, map_mul, map_mul, map_inv, projSubset_of_mem A ha,
          projSubset_of_mem A hb, hr1, hr2, graffArtinRep_sigma_strandSucc]
      · rw [graffArtinRep_sigma_of_ne i hk1 hk2]
        by_cases hkA : k ∈ A.val
        · rw [projSubset_of_mem A hkA]
          have hne1 : (A.val.orderIsoOfFin A.property).symm ⟨k, hkA⟩ ≠ strand r := fun h ↦
            hk1 (congrArg Subtype.val ((A.val.orderIsoOfFin A.property).symm.injective
                (h.trans hr1.symm)))
          have hne2 : (A.val.orderIsoOfFin A.property).symm ⟨k, hkA⟩ ≠ strandSucc r := fun h ↦
            hk2 (congrArg Subtype.val ((A.val.orderIsoOfFin A.property).symm.injective
                (h.trans hr2.symm)))
          rw [graffArtinRep_sigma_of_ne r hne1 hne2]
        · rw [projSubset_of_notMem A hkA, map_one]
  · have ha' : strand i ∉ (swapSubset i A).val := by
      rwa [mem_swapSubset_iff, transposition_apply_strand]
    have hb' : strandSucc i ∈ (swapSubset i A).val := by
      rwa [mem_swapSubset_iff, transposition_apply_strandSucc]
    rw [cocycleGen_eq_one (fun h ↦ hb h.2), map_one, MulAut.one_apply]
    by_cases hk1 : k = strand i
    · subst hk1
      rw [graffArtinRep_sigma_strand, projSubset_of_mem _ hb', projSubset_of_mem A ha]
      congr 1; apply Fin.ext
      rw [← rankIn_eq_val_orderIsoOfFin_symm (swapSubset i A).property hb',
        ← rankIn_eq_val_orderIsoOfFin_symm A.property ha]
      exact rankIn_map_transposition_strandSucc A.val i hb
    · by_cases hk2 : k = strandSucc i
      · subst hk2
        rw [graffArtinRep_sigma_strandSucc, map_mul, map_mul, map_inv,
          projSubset_of_notMem _ ha', projSubset_of_mem _ hb', projSubset_of_notMem A hb]
        group
      · rw [graffArtinRep_sigma_of_ne i hk1 hk2, projSubset_swapSubset_of_ne i A hk1 hk2]
  · have ha' : strand i ∈ (swapSubset i A).val := by
      rwa [mem_swapSubset_iff, transposition_apply_strand]
    have hb' : strandSucc i ∉ (swapSubset i A).val := by
      rwa [mem_swapSubset_iff, transposition_apply_strandSucc]
    rw [cocycleGen_eq_one (fun h ↦ ha h.1), map_one, MulAut.one_apply]
    by_cases hk1 : k = strand i
    · subst hk1
      rw [graffArtinRep_sigma_strand, projSubset_of_notMem _ hb', projSubset_of_notMem A ha]
    · by_cases hk2 : k = strandSucc i
      · subst hk2
        rw [graffArtinRep_sigma_strandSucc, map_mul, map_mul, map_inv,
          projSubset_of_notMem _ hb', projSubset_of_mem _ ha', projSubset_of_mem A hb,
          inv_one, one_mul, mul_one]
        congr 1; apply Fin.ext
        rw [← rankIn_eq_val_orderIsoOfFin_symm (swapSubset i A).property ha',
          ← rankIn_eq_val_orderIsoOfFin_symm A.property hb]
        exact rankIn_map_transposition_strand A.val i ha
      · rw [graffArtinRep_sigma_of_ne i hk1 hk2, projSubset_swapSubset_of_ne i A hk1 hk2]
  · rw [swapSubset_eq_self i A (iff_of_false ha hb), cocycleGen_eq_one (fun h ↦ ha h.1),
      map_one, MulAut.one_apply]
    by_cases hk1 : k = strand i
    · subst hk1
      rw [graffArtinRep_sigma_strand, projSubset_of_notMem A hb, projSubset_of_notMem A ha]
    · by_cases hk2 : k = strandSucc i
      · subst hk2
        rw [graffArtinRep_sigma_strandSucc, map_mul, map_mul, map_inv,
          projSubset_of_notMem A hb, projSubset_of_notMem A ha, inv_one, one_mul, mul_one]
      · rw [graffArtinRep_sigma_of_ne i hk1 hk2]

private lemma projSubset_graffArtinRep_cocycle {n p : ℕ} (b : BraidGroup n)
    (A : StrandSubset n p) (x : FreeGroup (Fin n)) :
    projSubset ((strandCocycleHom n p b).perm A) (graffArtinRep n b x) =
      graffArtinRep p ((strandCocycleHom n p b).cocycle A) (projSubset A x) := by
  induction b using sigma_induction_on generalizing A x with
  | sigma i =>
    have hcomp : (projSubset (swapSubset i A)).comp (graffArtinRep n (sigma i)).toMonoidHom =
        (graffArtinRep p (cocycleGen i A)).toMonoidHom.comp (projSubset A) :=
      FreeGroup.ext_hom _ _ (projSubset_graffArtinRep_sigma i A)
    have hx := DFunLike.congr_fun hcomp x
    rw [strandCocycleHom, lift_sigma]; exact hx
  | one =>
    have hp : (1 : StrandCocycle n p).perm A = A := rfl
    have hc : (1 : StrandCocycle n p).cocycle A = 1 := rfl
    rw [map_one (strandCocycleHom n p), map_one (graffArtinRep n), MulAut.one_apply, hp, hc,
      map_one]; rfl
  | mul u v ihu ihv =>
    rw [map_mul (strandCocycleHom n p), map_mul (graffArtinRep n), MulAut.mul_apply]
    change projSubset ((strandCocycleHom n p u).perm ((strandCocycleHom n p v).perm A))
        (graffArtinRep n u (graffArtinRep n v x)) =
      graffArtinRep p ((strandCocycleHom n p u).cocycle ((strandCocycleHom n p v).perm A) *
        (strandCocycleHom n p v).cocycle A) (projSubset A x)
    rw [map_mul, MulAut.mul_apply, ihu ((strandCocycleHom n p v).perm A) (graffArtinRep n v x),
      ihv A x]
  | inv u ihu =>
    let A₀ : StrandSubset n p := (strandCocycleHom n p u)⁻¹.perm A
    have h1 := congrArg StrandCocycle.perm (map_mul (strandCocycleHom n p) u u⁻¹)
    rw [mul_inv_cancel, map_one] at h1
    have hperm : (strandCocycleHom n p u).perm A₀ = A := by
      have h2 := congrFun (congrArg DFunLike.coe h1.symm) A
      change ((strandCocycleHom n p u * strandCocycleHom n p u⁻¹).perm) A =
        ((1 : StrandCocycle n p).perm) A at h2
      rw [map_inv (strandCocycleHom n p) u] at h2; exact h2
    have hcoc : (strandCocycleHom n p u)⁻¹.cocycle A =
        ((strandCocycleHom n p u).cocycle A₀)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      change (strandCocycleHom n p u * (strandCocycleHom n p u)⁻¹).cocycle A = 1
      rw [mul_inv_cancel]; rfl
    have h := ihu A₀ (graffArtinRep n u⁻¹ x)
    rw [hperm, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h
    rw [map_inv (strandCocycleHom n p), hcoc, map_inv (graffArtinRep p)]
    have h2 := congrArg (fun z ↦ (graffArtinRep p ((strandCocycleHom n p u).cocycle A₀))⁻¹ z) h
    rw [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply] at h2
    exact h2.symm

/-- The strand-deletion homomorphism `forgetStrand S` intertwines `graffArtinRep` with the
free-group projection `projFree S`. -/
theorem projFree_graffArtinRep_forgetStrand {n : ℕ} (S : Finset (Fin n))
    (b : strandStab S) (x : FreeGroup (Fin n)) :
    projFree S (graffArtinRep n b.val x) =
      graffArtinRep S.card (forgetStrand S b) (projFree S x) := by
  have h := projSubset_graffArtinRep_cocycle b.val ⟨S, rfl⟩ x
  rw [strandCocycleHom_perm_stab b, projSubset_eq_projFree, ← forgetStrand_def S b] at h
  exact h

private def coordExpHom {α : Type*} [DecidableEq α] (a : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1

/-- Restricting the underlying permutation of `b ∈ strandStab S` along `S.orderEmbOfFin rfl`
equals the underlying permutation of `forgetStrand S b`. -/
theorem permHom_forgetStrand {n : ℕ} (S : Finset (Fin n)) (b : strandStab S)
    (k : Fin S.card) :
    S.orderEmbOfFin rfl (permHom S.card (forgetStrand S b) k) =
      permHom n b.val (S.orderEmbOfFin rfl k) := by
  let k₀ : Fin n := S.orderEmbOfFin rfl k
  have hk₀ : k₀ ∈ S := Finset.orderEmbOfFin_mem S rfl k
  have hpk₀ : permHom n b.val k₀ ∈ S := (mem_strandStab_iff.mp b.property k₀).mp hk₀
  obtain ⟨w, hw⟩ := exists_conj_graffArtinRep_of b.val k₀
  obtain ⟨w', hw'⟩ := exists_conj_graffArtinRep_of (forgetStrand S b) k
  have hproj := congrArg (projFree S) hw
  rw [projFree_graffArtinRep_forgetStrand S b (FreeGroup.of k₀)] at hproj
  have hpk : projFree S (FreeGroup.of k₀) = FreeGroup.of k := by
    rw [projFree_of_mem S hk₀]
    congr 1; apply (S.orderIsoOfFin rfl).injective
    rw [(S.orderIsoOfFin rfl).apply_symm_apply]
    exact Subtype.ext (Finset.coe_orderIsoOfFin_apply S rfl k)
  rw [hpk, hw', map_mul, map_mul, map_inv, projFree_of_mem S hpk₀] at hproj
  set q : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨permHom n b.val k₀, hpk₀⟩
  have hexp := congrArg (coordExpHom q) hproj
  simp only [coordExpHom, map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte] at hexp
  have hcomm : ∀ x y : Multiplicative ℤ, x * y * x⁻¹ = y := fun x y ↦ by
    rw [mul_comm x y, mul_inv_cancel_right]
  rw [hcomm, hcomm] at hexp
  have hq : permHom S.card (forgetStrand S b) k = q := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hexp
    have h0 := congrArg Multiplicative.toAdd hexp
    simp at h0
  rw [hq]
  change S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨permHom n b.val k₀, hpk₀⟩) = _
  rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨permHom n b.val k₀, hpk₀⟩)

/-- Deleting strands preserves purity: `forgetStrand S` maps `pureSubgroup n` into
`pureSubgroup S.card`. -/
theorem forgetStrand_mem_pureSubgroup {n : ℕ} (S : Finset (Fin n)) {b : BraidGroup n}
    (hb : b ∈ pureSubgroup n) :
    forgetStrand S ⟨b, pureSubgroup_le_strandStab S hb⟩ ∈ pureSubgroup S.card := by
  rw [mem_pureSubgroup]
  refine Equiv.Perm.ext fun k ↦ (S.orderEmbOfFin rfl).injective ?_
  rw [permHom_forgetStrand, mem_pureSubgroup.mp hb, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

/-- Non-vacuity witness on three strands: for `S = {0, 2} ⊆ Fin 3`, the braid
`σ₀ σ₁ σ₀` stabilizes `S` and maps under `forgetStrand S` to the nontrivial crossing `σ₀` in
`BraidGroup 2`. -/
theorem forgetStrand_three_zero_two_braid :
    let S : Finset (Fin 3) := {0, 2}
    let b : BraidGroup 3 := sigma ⟨0, by decide⟩ * sigma ⟨1, by decide⟩ * sigma ⟨0, by decide⟩
    ∃ hb : b ∈ strandStab S,
      forgetStrand S ⟨b, hb⟩ = sigma (n := S.card) ⟨0, by decide⟩ ∧
        forgetStrand S ⟨b, hb⟩ ≠ 1 := by
  intro S b
  have hb : b ∈ strandStab S := fun i ↦ by
    simp only [b, map_mul, permHom_sigma, Equiv.Perm.mul_apply]
    fin_cases i <;> simp [S, Fin.ext_iff, val_transposition_apply]
  have hS1 : (strandCocycleHom 3 S.card (sigma ⟨0, by decide⟩)).perm ⟨S, rfl⟩ =
      ⟨{1, 2}, by decide⟩ := Subtype.ext (by
    rw [strandCocycleHom_perm_val, permHom_sigma]
    ext x; fin_cases x <;> simp [S, Fin.ext_iff, val_transposition_apply])
  have hS2 : (strandCocycleHom 3 S.card (sigma ⟨1, by decide⟩)).perm ⟨{1, 2}, by decide⟩ =
      ⟨{1, 2}, by decide⟩ := Subtype.ext (by
    rw [strandCocycleHom_perm_val, permHom_sigma]
    ext x; fin_cases x <;> simp [Fin.ext_iff, val_transposition_apply])
  have hcomp : forgetStrand S ⟨b, hb⟩ =
      cocycleGen (n := 3) (p := S.card) ⟨0, by decide⟩ ⟨{1, 2}, by decide⟩ *
        cocycleGen (n := 3) (p := S.card) ⟨1, by decide⟩ ⟨{1, 2}, by decide⟩ *
        cocycleGen (n := 3) (p := S.card) ⟨0, by decide⟩ ⟨S, rfl⟩ := by
    rw [forgetStrand_def]; simp only [b, map_mul]
    change (strandCocycleHom 3 S.card (sigma ⟨0, by decide⟩)).cocycle
          ((strandCocycleHom 3 S.card (sigma ⟨1, by decide⟩)).perm
            ((strandCocycleHom 3 S.card (sigma ⟨0, by decide⟩)).perm ⟨S, rfl⟩)) *
        (strandCocycleHom 3 S.card (sigma ⟨1, by decide⟩)).cocycle
          ((strandCocycleHom 3 S.card (sigma ⟨0, by decide⟩)).perm ⟨S, rfl⟩) *
        (strandCocycleHom 3 S.card (sigma ⟨0, by decide⟩)).cocycle ⟨S, rfl⟩ = _
    rw [hS1, hS2, strandCocycleHom, lift_sigma, lift_sigma]; rfl
  have hc1 : cocycleGen (n := 3) (p := S.card) ⟨0, by decide⟩ ⟨S, rfl⟩ = 1 :=
    cocycleGen_eq_one fun ⟨_, h2⟩ ↦ by simp [S, Fin.ext_iff, val_strandSucc] at h2
  have hc3 : cocycleGen (n := 3) (p := S.card) ⟨0, by decide⟩ ⟨{1, 2}, by decide⟩ = 1 :=
    cocycleGen_eq_one fun ⟨h1, _⟩ ↦ by simp [Fin.ext_iff, val_strand] at h1
  have hmem1 : strand (n := 3) ⟨1, by decide⟩ ∈ ({1, 2} : Finset (Fin 3)) := by
    rw [show strand (n := 3) ⟨1, by decide⟩ = (1 : Fin 3) from Fin.ext (by simp)]; decide
  have hmem2 : strandSucc (n := 3) ⟨1, by decide⟩ ∈ ({1, 2} : Finset (Fin 3)) := by
    rw [show strandSucc (n := 3) ⟨1, by decide⟩ = (2 : Fin 3) from Fin.ext (by simp)]; decide
  have hfilt : ({1, 2} : Finset (Fin 3)).filter (· < strand (n := 3) ⟨1, by decide⟩) = ∅ := by
    ext y; fin_cases y <;> simp [Fin.lt_def, val_strand]
  have hc2 : cocycleGen (n := 3) (p := S.card) ⟨1, by decide⟩ ⟨{1, 2}, by decide⟩ =
      sigma (n := S.card) ⟨0, by decide⟩ := by
    rw [cocycleGen_eq_sigma hmem1 hmem2]; congr 1; simp only [rankIn, hfilt, Finset.card_empty]
  have hval : forgetStrand S ⟨b, hb⟩ = sigma (n := S.card) ⟨0, by decide⟩ := by
    rw [hcomp, hc1, hc2, hc3, one_mul, mul_one]
  exact ⟨hb, hval, fun heq ↦ sigma_ne_one ⟨0, by decide⟩ (hval.symm.trans heq)⟩

end FreeGroupIntertwining

end TauCeti.BraidGroup
