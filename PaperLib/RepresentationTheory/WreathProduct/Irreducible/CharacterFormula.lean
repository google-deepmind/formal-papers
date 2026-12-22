module

public import PaperLib.RepresentationTheory.WreathProduct.Irreducible.Parabolic

import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Base-Group Orthogonality and Parabolic Character Formula for Wreath Products

This module proves base-group isotypic orthogonality
(`RepresentationTheory.WreathProduct.sum_prod_character_eq_ite`), cycle-word orbit averaging
(`RepresentationTheory.WreathProduct.avg_prod_orbit_char_cycleWord`), and the character
factorization formula `RepresentationTheory.WreathProduct.character_sizedParabolicFDRep` for
fixed-size Young wreath parabolic representations.

## Main declarations

* `RepresentationTheory.WreathProduct.sum_prod_character_eq_ite`:
  normalized Hermitian orthogonality of base-group product characters on `ι → G`.
* `RepresentationTheory.WreathProduct.avg_prod_orbit_char_cycleWord`:
  cycle-word orbit averaging for wreath-product conjugacy actions.
* `RepresentationTheory.WreathProduct.sizedYoungPermSubgroup`,
  `RepresentationTheory.WreathProduct.sizedYoungPermMulEquiv`,
  `RepresentationTheory.WreathProduct.sizedYoungParabolic`,
  `RepresentationTheory.WreathProduct.sizedParabolicFDRep`:
  fixed-size Young parabolic subgroups and representations on `TauCeti.WreathProduct G (Fin n)`.
* `RepresentationTheory.WreathProduct.character_sizedParabolicFDRep`,
  `RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize_eq_ind`:
  factorization of the fixed-size parabolic character into Specht and cycle-word products and
  identification of `spechtKerberFDRepOfSize` with induction from `sizedYoungParabolic`.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace RepresentationTheory.WreathProduct

private def finCastOfEq {m n : ℕ} (h : m = n) (k : Fin m) : Fin n :=
  ⟨k.val, h ▸ k.isLt⟩

private lemma sigmaMk_finCastOfEq {r : ℕ} (f : Fin r → ℕ) (p : Σ i : Fin r, Fin (f i))
    {j : Fin r} (hp : p.1 = j) :
    (⟨j, finCastOfEq (congrArg f hp) p.2⟩ : Σ i : Fin r, Fin (f i)) = p := by
  rcases p with ⟨i, k⟩
  dsimp at hp
  subst hp
  rfl

private lemma blockSigmaEquiv_mk_finCastOfEq {r : ℕ} (lam : MultiPartition r)
    (x : Fin (MultiPartition.size lam)) {j : Fin r}
    (hp : ((blockSigmaEquiv lam).symm x).1 = j) :
    blockSigmaEquiv lam
      ⟨j, finCastOfEq (congrArg (fun i ↦ (lam i).card) hp)
        ((blockSigmaEquiv lam).symm x).2⟩ = x := by
  rw [sigmaMk_finCastOfEq (fun i ↦ (lam i).card) _ hp, (blockSigmaEquiv lam).apply_symm_apply]

/-! ### 3. Base-Group Orthogonality and Specht–Kerber Character Orthonormality -/

section Orthogonality

private instance instFiniteSemidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ ⟨x.left, x.right⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }

private noncomputable instance instInvertibleCardComplex (H : Type*) [Group H] [Finite H] :
    Invertible (Nat.card H : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **Base-group isotypic orthogonality on tensor factors**: on the direct-product base group
`ι → G`, the normalized Hermitian inner product of the product characters attached to tuples
`φ, ψ : ι → Fin r` of pairwise non-isomorphic simple `FDRep ℂ G` modules equals `1` if `φ = ψ`
and `0` otherwise. -/
theorem sum_prod_character_eq_ite {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j)) (φ ψ : ι → Fin r) :
    ((Nat.card G : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ f : ι → G, (∏ x : ι, (E (φ x)).character (f x)) *
          star (∏ x : ι, (E (ψ x)).character (f x)) =
      if φ = ψ then 1 else 0 := by
  have hterm (f : ι → G) :
      (∏ x : ι, (E (φ x)).character (f x)) * star (∏ x : ι, (E (ψ x)).character (f x)) =
        ∏ x : ι, (E (φ x)).character (f x) * star ((E (ψ x)).character (f x)) := by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun x (g : G) ↦ (E (φ x)).character g * star ((E (ψ x)).character g)),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  have hfactor (x : ι) :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (E (φ x)).character g * star ((E (ψ x)).character g) =
        if φ x = ψ x then 1 else 0 := by
    have hconj (g : G) : star ((E (ψ x)).character g) = (E (ψ x)).character g⁻¹ :=
      FDRep.conj_char (E (ψ x)) g
    simp_rw [hconj]
    have hcp : TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (E (φ x)))
        (TauCeti.ClassFunction.ofFDRep (E (ψ x))) =
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, (E (φ x)).character g * (E (ψ x)).character g⁻¹ := by
      rw [TauCeti.ClassFunction.characterPairing_apply]
      simp only [TauCeti.ClassFunction.ofFDRep_apply]
    rw [← hcp]
    by_cases hx : φ x = ψ x
    · rw [hx, ite_eq_left rfl, TauCeti.ClassFunction.characterPairing_ofFDRep_self]
    · rw [ite_eq_right hx,
        TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero _ _ (hind hx)]
  simp_rw [hfactor]
  by_cases hφψ : φ = ψ
  · subst hφψ
    simp
  · rw [ite_eq_right hφψ]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hφψ
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx₀)

/-! #### Private helpers for Frobenius reciprocity and cycle-word orbit averaging -/

/-- Chosen representative element in an orbit `O` of `Subgroup.zpowers σ`. -/
noncomputable def orbitBase {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) : Fin n :=
  O.nonempty_orbit.choose

/-- `orbitBase σ O` lies in the orbit `O`. -/
theorem orbitBase_mem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    orbitBase σ O ∈ O.orbit :=
  O.nonempty_orbit.choose_spec

/-- The orbit `O.orbit` equals the `Subgroup.zpowers σ`-orbit of `orbitBase σ O`. -/
theorem orbit_eq_orbit_orbitBase {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    O.orbit = MulAction.orbit (Subgroup.zpowers σ) (orbitBase σ O) := by
  conv_lhs =>
    rw [← MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem σ O),
      MulAction.orbitRel.Quotient.orbit_mk]

private noncomputable def orbitPointEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    Fin (Nat.card O.orbit) ≃ O.orbit := by
  classical
  let _ : Fintype O.orbit := Fintype.ofFinite _
  have hm_eq : Function.minimalPeriod σ (orbitBase σ O) = Nat.card O.orbit := by
    change Function.minimalPeriod (σ • ·) (orbitBase σ O) = Nat.card O.orbit
    rw [MulAction.minimalPeriod_eq_card, ← Nat.card_eq_fintype_card, ← orbit_eq_orbit_orbitBase]
  let f : Fin (Nat.card O.orbit) → O.orbit := fun j ↦
    ⟨(σ ^ (j : ℕ)) (orbitBase σ O), MulAction.orbitRel.Quotient.mapsTo_smul_orbit
      (⟨σ ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _⟩ : Subgroup.zpowers σ)
      O (orbitBase_mem σ O)⟩
  have hinj_lt {a b : Fin (Nat.card O.orbit)} (hab : (a : ℕ) < (b : ℕ)) : f a ≠ f b := fun h ↦ by
    have hper : Function.IsPeriodicPt σ ((b : ℕ) - (a : ℕ)) (orbitBase σ O) := by
      change (σ ^ ((b : ℕ) - (a : ℕ))) (orbitBase σ O) = orbitBase σ O
      exact (σ ^ (a : ℕ)).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
        exact (congrArg Subtype.val h).symm)
    have hm_le := hper.minimalPeriod_le (Nat.sub_pos_of_lt hab)
    have hb := b.isLt; omega
  have hinj : Function.Injective f := fun a b h ↦ by
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with hab | hab | hab
    · exact (hinj_lt hab h).elim
    · exact Fin.ext hab
    · exact (hinj_lt hab h.symm).elim
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩)

private noncomputable def orbitCycleWord {G : Type*} [Group G] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))
    (g : O.orbit → G) : G :=
  ((List.finRange (Nat.card O.orbit)).reverse.map fun j ↦ g (orbitPointEquiv σ O j)).prod

private lemma cycleWord_orbitBase_eq_orbitCycleWord {G : Type*} [Group G] {n : ℕ}
    (f : Fin n → G) (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    TauCeti.WreathProduct.cycleWord (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O) =
      orbitCycleWord σ O (fun x ↦ f x.val) := by
  rw [TauCeti.WreathProduct.cycleWord_def, orbitCycleWord]
  congr 1
  have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers σ) (orbitBase σ O)) =
      Nat.card O.orbit := by rw [← orbit_eq_orbit_orbitBase]
  have hleft : (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)).left = f := rfl
  have hright : (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)).right = σ := rfl
  rw [hleft, hright, hcard]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
    List.length_finRange, List.getElem_finRange]
  dsimp [orbitPointEquiv]
  rfl

private lemma single_orbit_cycleWord_sum {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))
    [Fintype O.orbit] (A B : FDRep ℂ G) :
    ∑ g : O.orbit → G,
      A.character (orbitCycleWord σ O g) * B.character ((orbitCycleWord σ O g)⁻¹) =
    (Nat.card G : ℂ) ^ (Nat.card O.orbit - 1) *
      ∑ u : G, A.character u * B.character u⁻¹ := by
  classical
  have hm_pos : 0 < Nat.card O.orbit := by
    have : Nonempty O.orbit := O.nonempty_orbit.to_subtype
    exact Nat.card_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hnc : O.orbit.ncard = k + 1 := by
    rw [← Nat.card_coe_set_eq, hk]
  let e1 : (Fin (k + 1) → G) ≃ (O.orbit → G) :=
    Equiv.piCongrLeft' (fun _ ↦ G) ((finCongr hk.symm).trans (orbitPointEquiv σ O))
  have hword (v : Fin (k + 1) → G) :
      orbitCycleWord σ O (e1 v) =
        (((List.finRange k).map Fin.succ).reverse.map v).prod * v 0 := by
    rw [orbitCycleWord]
    have hmap : ((List.finRange (Nat.card O.orbit)).reverse.map
        fun j ↦ e1 v (orbitPointEquiv σ O j)) =
        (List.finRange (k + 1)).reverse.map v := by
      refine List.ext_getElem (by simp [hnc]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange, e1, Equiv.piCongrLeft'_apply]
      congr 1
      apply ((finCongr hk.symm).trans (orbitPointEquiv σ O)).injective
      rw [Equiv.apply_symm_apply]
      dsimp only [Equiv.trans_apply]
      congr 1
      apply Fin.ext
      simp only [finCongr_apply, Fin.val_cast]
      omega
    rw [hmap, List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
  refine (Equiv.sum_comp e1 fun g : O.orbit → G ↦ A.character (orbitCycleWord σ O g) *
      B.character ((orbitCycleWord σ O g)⁻¹)).symm.trans ?_
  refine (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ G)) fun v : Fin (k + 1) → G ↦
      A.character (orbitCycleWord σ O (e1 v)) *
      B.character ((orbitCycleWord σ O (e1 v))⁻¹)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  have hinner (w : Fin k → G) :
      (∑ u₀ : G,
        A.character (orbitCycleWord σ O (e1 (Fin.consEquiv (fun _ : Fin (k + 1) ↦ G) (u₀, w)))) *
        B.character ((orbitCycleWord σ O
          (e1 (Fin.consEquiv (fun _ : Fin (k + 1) ↦ G) (u₀, w))))⁻¹)) =
      ∑ u : G, A.character u * B.character u⁻¹ := by
    set P : G := (((List.finRange k).map Fin.succ).reverse.map fun j ↦ Fin.cons (1 : G) w j).prod
    have hP (u₀ : G) :
        orbitCycleWord σ O (e1 (Fin.consEquiv (fun _ : Fin (k + 1) ↦ G) (u₀, w))) = P * u₀ := by
      rw [hword]
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
      congr 2
      refine List.map_congr_left fun j hj ↦ ?_
      rw [List.mem_reverse, List.mem_map] at hj
      obtain ⟨i, -, rfl⟩ := hj
      rfl
    have hinner' :
        (∑ u₀ : G, A.character (P * u₀) * B.character ((P * u₀)⁻¹)) =
        ∑ u : G, A.character u * B.character u⁻¹ :=
      Fintype.sum_equiv (Equiv.mulLeft P) _ _ fun _ ↦ rfl
    simpa only [hP] using hinner'
  rw [Finset.sum_comm, Finset.sum_congr rfl fun w _ ↦ hinner w, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Fintype.card_eq_nat_card, hk]
  rfl

/-- **Cycle-word orbit averaging**: averaged over `f : Fin n → G`, the product of
character values on cycle words is `1` when block labels agree on every `σ`-orbit and `0`
otherwise. -/
theorem avg_prod_orbit_char_cycleWord {G : Type*} [Group G] [Fintype G] {n r : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (σ : Equiv.Perm (Fin n))
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))]
    (φ ψ : Fin n → Fin r)
    (hφ : ∀ x, φ (σ x) = φ x) (hψ : ∀ x, ψ (σ x) = ψ x) :
    ((Nat.card G : ℂ) ^ n)⁻¹ *
      ∑ f : Fin n → G,
        (∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
          (E (φ (orbitBase σ O))).character
            (TauCeti.WreathProduct.cycleWord
              (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O))) *
        (∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
          (E (ψ (orbitBase σ O))).character
            ((TauCeti.WreathProduct.cycleWord
              (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O))⁻¹)) =
      if φ = ψ then 1 else 0 := by
  classical
  let _ : ∀ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n), Fintype O.orbit :=
    fun _ ↦ Fintype.ofFinite _
  let eOrb := MulAction.selfEquivSigmaOrbits' (Subgroup.zpowers σ) (Fin n)
  let eFun : (∀ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n), O.orbit → G) ≃
      (Fin n → G) :=
    (Equiv.piCurry fun (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))
      (_ : O.orbit) ↦ G).symm.trans (Equiv.piCongrLeft' (fun _ ↦ G) eOrb.symm)
  have hrew (F : ∀ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n), O.orbit → G) :
      (∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
        (E (φ (orbitBase σ O))).character
          (TauCeti.WreathProduct.cycleWord
            (⟨eFun F, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O))) *
      (∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
        (E (ψ (orbitBase σ O))).character
          ((TauCeti.WreathProduct.cycleWord
            (⟨eFun F, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O))⁻¹)) =
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
        (E (φ (orbitBase σ O))).character (orbitCycleWord σ O (F O)) *
        (E (ψ (orbitBase σ O))).character ((orbitCycleWord σ O (F O))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun O _ ↦ ?_
    have hF (x : O.orbit) : eFun F x.val = F O x := by
      have hx : eOrb.symm (⟨O, x⟩ :
          Σ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n), ω.orbit) = x.val := rfl
      change Sigma.uncurry F (eOrb x.val) = F O x
      rw [← hx, eOrb.apply_symm_apply]
      rfl
    simp_rw [cycleWord_orbitBase_eq_orbitCycleWord, hF]
  rw [← Equiv.sum_comp eFun]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun O (g : O.orbit → G) ↦
    (E (φ (orbitBase σ O))).character (orbitCycleWord σ O g) *
      (E (ψ (orbitBase σ O))).character ((orbitCycleWord σ O g)⁻¹))]
  have hsum_card :
      (∑ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n), Nat.card O.orbit) = n := by
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, ← Fintype.card_congr eOrb, Fintype.card_fin]
  have hpow :
      (Nat.card G : ℂ) ^ n =
        ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
          (Nat.card G : ℂ) ^ (Nat.card O.orbit - 1) * (Nat.card G : ℂ) := by
    have hterm (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
        (Nat.card G : ℂ) ^ (Nat.card O.orbit - 1) * (Nat.card G : ℂ) =
          (Nat.card G : ℂ) ^ Nat.card O.orbit := by
      have hm_pos : 0 < Nat.card O.orbit := by
        have : Nonempty O.orbit := O.nonempty_orbit.to_subtype
        exact Nat.card_pos
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    calc
      (Nat.card G : ℂ) ^ n
        = (Nat.card G : ℂ) ^
            ∑ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n), Nat.card O.orbit :=
          congrArg ((Nat.card G : ℂ) ^ ·) hsum_card.symm
      _ = ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
            (Nat.card G : ℂ) ^ Nat.card O.orbit :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
            (Nat.card G : ℂ) ^ (Nat.card O.orbit - 1) * (Nat.card G : ℂ) :=
          Finset.prod_congr rfl fun O _ ↦ (hterm O).symm
  rw [hpow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hfactor (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
      ((Nat.card G : ℂ) ^ (Nat.card O.orbit - 1) * (Nat.card G : ℂ))⁻¹ *
        ∑ g : O.orbit → G,
          (E (φ (orbitBase σ O))).character (orbitCycleWord σ O g) *
          (E (ψ (orbitBase σ O))).character ((orbitCycleWord σ O g)⁻¹) =
        if φ (orbitBase σ O) = ψ (orbitBase σ O) then 1 else 0 := by
    rw [single_orbit_cycleWord_sum, mul_inv,
      mul_comm ((Nat.card G : ℂ) ^ (Nat.card O.orbit - 1))⁻¹,
      mul_assoc (Nat.card G : ℂ)⁻¹,
      ← mul_assoc ((Nat.card G : ℂ) ^ (Nat.card O.orbit - 1))⁻¹,
      inv_mul_cancel₀ (pow_ne_zero _ (Invertible.ne_zero _)), one_mul]
    have hcp : TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (E (φ (orbitBase σ O))))
        (TauCeti.ClassFunction.ofFDRep (E (ψ (orbitBase σ O)))) =
        (Nat.card G : ℂ)⁻¹ *
          ∑ u : G,
            (E (φ (orbitBase σ O))).character u *
            (E (ψ (orbitBase σ O))).character u⁻¹ := by
      rw [TauCeti.ClassFunction.characterPairing_apply]
      simp only [TauCeti.ClassFunction.ofFDRep_apply]
    rw [← hcp]
    by_cases hO : φ (orbitBase σ O) = ψ (orbitBase σ O)
    · rw [hO, ite_eq_left rfl, TauCeti.ClassFunction.characterPairing_ofFDRep_self]
    · rw [ite_eq_right hO,
        TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero _ _ (hind hO)]
  simp_rw [hfactor]
  have hconst (h : Fin n → Fin r) (hh : ∀ x, h (σ x) = h x)
      (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))
      {y : Fin n} (hy : y ∈ O.orbit) : h y = h (orbitBase σ O) := by
    have hpow_eq (m : ℕ) (x : Fin n) : h ((σ ^ m) x) = h x := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hh, ih]
    have hy' : y ∈ MulAction.orbit (Subgroup.zpowers σ) (orbitBase σ O) := by
      rwa [← orbit_eq_orbit_orbitBase]
    obtain ⟨⟨_, z, rfl⟩, rfl⟩ := hy'
    change h ((σ ^ z) (orbitBase σ O)) = h (orbitBase σ O)
    cases z with
    | ofNat m => exact hpow_eq m _
    | negSucc m =>
      have hc := hpow_eq (m + 1) ((σ ^ Int.negSucc m) (orbitBase σ O))
      have hcancel : (σ ^ (m + 1)) ((σ ^ Int.negSucc m) (orbitBase σ O)) = orbitBase σ O := by
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
        have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        rw [h0, zpow_zero, Equiv.Perm.coe_one, id_eq]
      rwa [hcancel, eq_comm] at hc
  by_cases hφψ : φ = ψ
  · subst hφψ
    simp
  · rw [ite_eq_right hφψ]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hφψ
    let O₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n) := Quotient.mk'' x₀
    have hx₀_mem : x₀ ∈ O₀.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr rfl
    have hne₀ : φ (orbitBase σ O₀) ≠ ψ (orbitBase σ O₀) := by
      rwa [← hconst φ hφ O₀ hx₀_mem, ← hconst ψ hψ O₀ hx₀_mem]
    exact Finset.prod_eq_zero (Finset.mem_univ O₀) (ite_eq_right hne₀)

/-! #### Sized parabolic subgroups and character factorization -/

private noncomputable def sizedWreathEquiv (G : Type*) [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    TauCeti.WreathProduct G (Fin (MultiPartition.size lam.val)) ≃*
      TauCeti.WreathProduct G (Fin n) :=
  TauCeti.WreathProduct.congr (finCongr lam.property)

private lemma sizedWreathEquiv_symm_eq (G : Type*) [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    (sizedWreathEquiv G lam).symm = TauCeti.WreathProduct.congr (finCongr lam.property.symm) := by
  apply MulEquiv.ext fun x ↦ (sizedWreathEquiv G lam).injective ?_
  rw [MulEquiv.apply_symm_apply]
  apply SemidirectProduct.ext
  · funext j
    rw [sizedWreathEquiv, TauCeti.WreathProduct.congr_left, TauCeti.WreathProduct.congr_left]
    simp
  · rw [sizedWreathEquiv, TauCeti.WreathProduct.congr_right, TauCeti.WreathProduct.congr_right]
    ext k
    simp

/-- Block index in `Fin r` of `x : Fin n` for a fixed-size multipartition `lam`. -/
def sizedBlockLabel {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (x : Fin n) : Fin r :=
  blockLabel lam.val (finCongr lam.property.symm x)

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.sizedBlockLabel`. -/
theorem sizedBlockLabel_def {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (x : Fin n) :
    sizedBlockLabel lam x = blockLabel lam.val (finCongr lam.property.symm x) := (rfl)

/-- Fixed-size Young permutation subgroup in `Equiv.Perm (Fin n)`. -/
def sizedYoungPermSubgroup {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Subgroup (Equiv.Perm (Fin n)) :=
  (youngPermSubgroup lam.val).comap (Equiv.permCongrHom (finCongr lam.property.symm)).toMonoidHom

/-- Membership in `sizedYoungPermSubgroup lam` is invariance of `sizedBlockLabel lam`. -/
@[simp]
theorem mem_sizedYoungPermSubgroup_iff {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (σ : Equiv.Perm (Fin n)) :
    σ ∈ sizedYoungPermSubgroup lam ↔
      ∀ x : Fin n, sizedBlockLabel lam (σ x) = sizedBlockLabel lam x := by
  have hmem : σ ∈ sizedYoungPermSubgroup lam ↔
      ∀ y, blockLabel lam.val ((finCongr lam.property.symm) (σ ((finCongr lam.property) y))) =
          blockLabel lam.val y :=
    (Subgroup.mem_comap).trans (mem_youngPermSubgroup_iff lam.val _)
  rw [hmem]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · simpa [sizedBlockLabel] using h (finCongr lam.property.symm x)
  · simpa [sizedBlockLabel] using h (finCongr lam.property y)

/-- Canonical product decomposition of `sizedYoungPermSubgroup lam`. -/
def sizedYoungPermMulEquiv {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    sizedYoungPermSubgroup lam ≃* ∀ j : Fin r, Equiv.Perm (Fin (lam.val j).card) where
  toFun σ := youngPermSubgroupMulEquiv lam.val
    ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩
  invFun φ :=
    ⟨Equiv.permCongrHom (finCongr lam.property) ((youngPermSubgroupMulEquiv lam.val).symm φ), by
      have hperm : Equiv.permCongrHom (finCongr lam.property.symm)
          (Equiv.permCongrHom (finCongr lam.property)
              ((youngPermSubgroupMulEquiv lam.val).symm φ)) =
          ((youngPermSubgroupMulEquiv lam.val).symm φ :
            Equiv.Perm (Fin (MultiPartition.size lam.val))) := by
        ext x; simp
      change Equiv.permCongrHom (finCongr lam.property.symm)
          (Equiv.permCongrHom (finCongr lam.property)
              ((youngPermSubgroupMulEquiv lam.val).symm φ)) ∈
        youngPermSubgroup lam.val
      rw [hperm]
      exact ((youngPermSubgroupMulEquiv lam.val).symm φ).property⟩
  left_inv σ := by
    apply Subtype.ext; ext x
    simp [(youngPermSubgroupMulEquiv lam.val).symm_apply_apply]
  right_inv φ := by
    have hperm : Equiv.permCongrHom (finCongr lam.property.symm)
        (Equiv.permCongrHom (finCongr lam.property) ((youngPermSubgroupMulEquiv lam.val).symm φ)) =
        ((youngPermSubgroupMulEquiv lam.val).symm φ :
          Equiv.Perm (Fin (MultiPartition.size lam.val))) := by
      ext x; simp
    have hsub : (⟨Equiv.permCongrHom (finCongr lam.property.symm)
        (Equiv.permCongrHom (finCongr lam.property) ((youngPermSubgroupMulEquiv lam.val).symm φ)),
        by rw [hperm]; exact ((youngPermSubgroupMulEquiv lam.val).symm φ).property⟩ :
        youngPermSubgroup lam.val) = (youngPermSubgroupMulEquiv lam.val).symm φ :=
      Subtype.ext hperm
    dsimp only
    rw [hsub, (youngPermSubgroupMulEquiv lam.val).apply_symm_apply]
  map_mul' σ τ := by
    rw [← map_mul (youngPermSubgroupMulEquiv lam.val)]
    congr 1

/-- Block action of `sizedYoungPermMulEquiv lam σ j` on
`finCongr lam.2 (blockSigmaEquiv lam.1 ⟨j, k⟩)`. -/
theorem blockSigmaEquiv_sizedYoungPermMulEquiv {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (σ : sizedYoungPermSubgroup lam) (j : Fin r) (k : Fin (lam.val j).card) :
    finCongr lam.property (blockSigmaEquiv lam.val ⟨j, sizedYoungPermMulEquiv lam σ j k⟩) =
      σ.val (finCongr lam.property (blockSigmaEquiv lam.val ⟨j, k⟩)) := by
  change finCongr lam.property (blockSigmaEquiv lam.val ⟨j, youngPermSubgroupMulEquiv lam.val
      ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ j k⟩) = _
  rw [blockSigmaEquiv_youngPermSubgroupMulEquiv]
  simp

/-- Fixed-size Young wreath parabolic subgroup in `TauCeti.WreathProduct G (Fin n)`. -/
def sizedYoungParabolic (G : Type*) [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Subgroup (TauCeti.WreathProduct G (Fin n)) :=
  (sizedYoungPermSubgroup lam).comap SemidirectProduct.rightHom

/-- Membership in `sizedYoungParabolic G lam`. -/
@[simp]
theorem mem_sizedYoungParabolic_iff {G : Type*} [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (π : TauCeti.WreathProduct G (Fin n)) :
    π ∈ sizedYoungParabolic G lam ↔ π.right ∈ sizedYoungPermSubgroup lam :=
  Iff.rfl

private noncomputable def sizedYoungParabolicEquiv (G : Type*) [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    sizedYoungParabolic G lam ≃* youngParabolic G lam.val where
  toFun π := ⟨(sizedWreathEquiv G lam).symm π.val, by
    rw [mem_youngParabolic_iff, sizedWreathEquiv_symm_eq, TauCeti.WreathProduct.congr_right]
    exact π.property⟩
  invFun π := ⟨sizedWreathEquiv G lam π.val, by
    rw [mem_sizedYoungParabolic_iff]
    change Equiv.permCongrHom (finCongr lam.property.symm) (sizedWreathEquiv G lam π.val).right ∈
      youngPermSubgroup lam.val
    have hr : (sizedWreathEquiv G lam π.val).right =
        Equiv.permCongrHom (finCongr lam.property) π.val.right :=
            TauCeti.WreathProduct.congr_right _ _
    have hperm : Equiv.permCongrHom (finCongr lam.property.symm)
        (Equiv.permCongrHom (finCongr lam.property) π.val.right) = π.val.right := by
      ext x; simp
    rw [hr, hperm]
    exact (mem_youngParabolic_iff lam.val π.val).mp π.property⟩
  left_inv π := Subtype.ext ((sizedWreathEquiv G lam).apply_symm_apply π.val)
  right_inv π := Subtype.ext ((sizedWreathEquiv G lam).symm_apply_apply π.val)
  map_mul' π₁ π₂ := Subtype.ext (map_mul (sizedWreathEquiv G lam).symm π₁.val π₂.val)

/-- Fixed-size Young parabolic representation on `sizedYoungParabolic G lam`. -/
noncomputable def sizedParabolicFDRep {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    FDRep ℂ (sizedYoungParabolic G lam) :=
  (Action.res (FGModuleCat ℂ) (sizedYoungParabolicEquiv G lam).toMonoidHom).obj
    (spechtKerberParabolicFDRep E lam.val)

/-- Cardinality of `sizedYoungParabolic G lam`. -/
theorem natCard_sizedYoungParabolic (G : Type*) [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Nat.card (sizedYoungParabolic G lam) =
      Nat.card G ^ n * Nat.card (sizedYoungPermSubgroup lam) := by
  let e : ((Fin n → G) × sizedYoungPermSubgroup lam) ≃ sizedYoungParabolic G lam :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.val⟩, p.2.property⟩
      invFun := fun π ↦ ⟨π.val.left, ⟨π.val.right, π.property⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin]

/-- Fiber cardinality of `sizedBlockLabel lam` over `j : Fin r`. -/
theorem card_blockLabel_fiber {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (j : Fin r) :
    Nat.card {x : Fin n | sizedBlockLabel lam x = j} = (lam.val j).card := by
  have hx_lbl (x : {x : Fin n | sizedBlockLabel lam x = j}) :
      ((blockSigmaEquiv lam.val).symm (finCongr lam.property.symm x.val)).1 = j :=
    (blockLabel_def lam.val _).symm.trans x.property
  let e : Fin (lam.val j).card ≃ {x : Fin n | sizedBlockLabel lam x = j} :=
    { toFun := fun k ↦ ⟨finCongr lam.property (blockSigmaEquiv lam.val ⟨j, k⟩), by
        simp [sizedBlockLabel]⟩
      invFun := fun x ↦
        finCastOfEq (congrArg (fun i ↦ (lam.val i).card) (hx_lbl x))
          ((blockSigmaEquiv lam.val).symm (finCongr lam.property.symm x.val)).2
      left_inv := fun k ↦ by
        apply Fin.ext
        have hk : (blockSigmaEquiv lam.val).symm
            (finCongr lam.property.symm (finCongr lam.property
                (blockSigmaEquiv lam.val ⟨j, k⟩))) = ⟨j, k⟩ := by
          simp
        exact congrArg (fun p : Σ i : Fin r, Fin (lam.val i).card ↦ (p.2 : ℕ)) hk
      right_inv := fun x ↦ Subtype.ext
        ((finCongr lam.property).eq_symm_apply.mp
          (blockSigmaEquiv_mk_finCastOfEq lam.val (finCongr lam.property.symm x.val) (hx_lbl x))) }
  rw [← Nat.card_congr e, Nat.card_fin]

/-- Character identification of `spechtKerberFDRepOfSize` with induction from
`sizedYoungParabolic`. -/
theorem character_spechtKerberFDRepOfSize_eq_ind {G : Type*} [Group G] [Finite G] {r n : ℕ}
    [Finite (TauCeti.WreathProduct G (Fin n))]
    (E : Fin r → FDRep ℂ G) (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (π : TauCeti.WreathProduct G (Fin n)) :
    (spechtKerberFDRepOfSize E n lam).character π =
      (TauCeti.indFDRep (sizedParabolicFDRep E lam)).character π := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TauCeti.WreathProduct G (Fin n)) := Fintype.ofFinite _
  let _ : Fintype (TauCeti.WreathProduct G (Fin (MultiPartition.size lam.val))) :=
    Fintype.ofEquiv ((Fin (MultiPartition.size lam.val) → G) ×
        Equiv.Perm (Fin (MultiPartition.size lam.val)))
      { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun x ↦ ⟨x.left, x.right⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }
  have hres : (spechtKerberFDRepOfSize E n lam).character π =
      (TauCeti.indFDRep (spechtKerberParabolicFDRep E lam.val)).character
        ((sizedWreathEquiv G lam).symm π) := by
    rw [spechtKerberFDRepOfSize_def, spechtKerberFDRep_def, FDRep.character_actionRes,
      sizedWreathEquiv_symm_eq]
    rfl
  rw [hres, TauCeti.character_ind (IsUnit.mk0 _ (Invertible.ne_zero _)),
    TauCeti.character_ind (IsUnit.mk0 _ (Invertible.ne_zero _))]
  have hcard : Nat.card (youngParabolic G lam.val) = Nat.card (sizedYoungParabolic G lam) :=
    Nat.card_congr (sizedYoungParabolicEquiv G lam).toEquiv.symm
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun x _ ↦ sizedWreathEquiv G lam x)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (sizedWreathEquiv G lam).injective h)
    (fun y _ ↦ ⟨(sizedWreathEquiv G lam).symm y, Finset.mem_univ _,
      (sizedWreathEquiv G lam).apply_symm_apply y⟩)
    fun x _ ↦ ?_
  have hconj : x⁻¹ * ((sizedWreathEquiv G lam).symm π) * x =
      (sizedWreathEquiv G lam).symm
        ((sizedWreathEquiv G lam x)⁻¹ * π * sizedWreathEquiv G lam x) := by
    rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]
  have hmem_iff : x⁻¹ * ((sizedWreathEquiv G lam).symm π) * x ∈ youngParabolic G lam.val ↔
      (sizedWreathEquiv G lam x)⁻¹ * π * sizedWreathEquiv G lam x ∈ sizedYoungParabolic G lam := by
    rw [hconj, mem_youngParabolic_iff, mem_sizedYoungParabolic_iff]
    have hr : ((sizedWreathEquiv G lam).symm
        ((sizedWreathEquiv G lam x)⁻¹ * π * sizedWreathEquiv G lam x)).right =
        Equiv.permCongrHom (finCongr lam.property.symm)
          (((sizedWreathEquiv G lam x)⁻¹ * π * sizedWreathEquiv G lam x).right) := by
      rw [sizedWreathEquiv_symm_eq, TauCeti.WreathProduct.congr_right]
      rfl
    rw [hr]
    rfl
  by_cases hx : (sizedWreathEquiv G lam x)⁻¹ * π * sizedWreathEquiv G lam x ∈
      sizedYoungParabolic G lam
  · have hx' : x⁻¹ * ((sizedWreathEquiv G lam).symm π) * x ∈ youngParabolic G lam.val :=
      hmem_iff.mpr hx
    rw [dite_eq_left hx', dite_eq_left hx]
    change (spechtKerberParabolicFDRep E lam.val).character
        ⟨x⁻¹ * ((sizedWreathEquiv G lam).symm π) * x, hx'⟩ =
      (spechtKerberParabolicFDRep E lam.val).character
        ⟨(sizedWreathEquiv G lam).symm
          ((sizedWreathEquiv G lam x)⁻¹ * π * sizedWreathEquiv G lam x), hconj ▸ hx'⟩
    congr 1
    exact Subtype.ext hconj
  · have hx' : x⁻¹ * ((sizedWreathEquiv G lam).symm π) * x ∉ youngParabolic G lam.val :=
      fun h ↦ hx (hmem_iff.mp h)
    rw [dite_eq_right hx', dite_eq_right hx]

private noncomputable def sizedOrbitSigmaEquiv {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (σ : sizedYoungPermSubgroup lam) :
    (Σ j : Fin r, MulAction.orbitRel.Quotient
        (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card)) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n) := by
  let e : (Σ j : Fin r, Fin (lam.val j).card) ≃ Fin n :=
    (blockSigmaEquiv lam.val).trans (finCongr lam.property)
  have he_conj (j : Fin r) (k : Fin (lam.val j).card) :
      e ⟨j, sizedYoungPermMulEquiv lam σ j k⟩ = σ.val (e ⟨j, k⟩) := by
    change (finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, youngPermSubgroupMulEquiv lam.val
        ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ j k⟩) =
      σ.val ((finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, k⟩))
    rw [blockSigmaEquiv_youngPermSubgroupMulEquiv]
    simp
  have he_zpow (j : Fin r) (z : ℤ) (k : Fin (lam.val j).card) :
      e ⟨j, ((sizedYoungPermMulEquiv lam σ j) ^ z) k⟩ = (σ.val ^ z) (e ⟨j, k⟩) := by
    have hpow (m : ℕ) (k : Fin (lam.val j).card) :
        e ⟨j, ((sizedYoungPermMulEquiv lam σ j) ^ m) k⟩ = (σ.val ^ m) (e ⟨j, k⟩) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, he_conj, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
    cases z with
    | ofNat m => exact hpow m k
    | negSucc m =>
      apply (σ.val ^ (m + 1)).injective
      change (σ.val ^ (m + 1)) (e ⟨j, ((sizedYoungPermMulEquiv lam σ j) ^ Int.negSucc m) k⟩) =
        (σ.val ^ (m + 1)) ((σ.val ^ Int.negSucc m) (e ⟨j, k⟩))
      rw [← hpow (m + 1), ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
        ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
      have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
      rw [h0, zpow_zero, zpow_zero]
      rfl
  refine Equiv.ofBijective
    (fun p ↦ Quotient.mk'' (e ⟨p.1, orbitBase (sizedYoungPermMulEquiv lam σ p.1) p.2⟩))
    ⟨?_, ?_⟩
  · rintro ⟨j₁, O₁⟩ ⟨j₂, O₂⟩ h
    obtain ⟨⟨_, z, rfl⟩, hz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
    simp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz
    rw [← he_zpow] at hz
    have hinj := e.injective hz
    obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.mp hinj
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hmem : orbitBase (sizedYoungPermMulEquiv lam σ j₂) O₁ ∈ O₂.orbit := by
      rw [← eq_of_heq hk]
      exact MulAction.orbitRel.Quotient.mapsTo_smul_orbit
        (⟨(sizedYoungPermMulEquiv lam σ j₂) ^ z,
          Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z⟩) O₂ (orbitBase_mem _ O₂)
    exact (MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem _ O₁)).symm.trans
      (MulAction.orbitRel.Quotient.mem_orbit.mp hmem)
  · intro O
    rcases hjk : e.symm (orbitBase σ O) with ⟨j, k⟩
    let O_j : MulAction.orbitRel.Quotient
        (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card) :=
      Quotient.mk'' k
    refine ⟨⟨j, O_j⟩, ?_⟩
    have hmem_base : orbitBase (sizedYoungPermMulEquiv lam σ j) O_j ∈
        MulAction.orbit (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) k := by
      have hm := orbitBase_mem (sizedYoungPermMulEquiv lam σ j) O_j
      rwa [← MulAction.orbitRel.Quotient.orbit_mk]
    obtain ⟨⟨_, z, rfl⟩, hz⟩ := hmem_base
    simp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz
    have h1 : Quotient.mk'' (e ⟨j, orbitBase (sizedYoungPermMulEquiv lam σ j) O_j⟩) =
        (Quotient.mk'' (e ⟨j, k⟩) :
          MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n)) := by
      apply Quotient.sound
      exact MulAction.orbitRel_apply.mpr
        ⟨⟨σ.val ^ z, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z⟩, by
          simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
          rw [← he_zpow, hz]⟩
    dsimp only
    rw [h1]
    have hek : e ⟨j, k⟩ = orbitBase σ O := by
      rw [← hjk, e.apply_symm_apply]
    rw [hek]
    have hm : orbitBase σ O ∈ MulAction.orbitRel.Quotient.orbit O := O.nonempty_orbit.choose_spec
    exact MulAction.orbitRel.Quotient.mem_orbit.mp hm

/-- Product of complex Specht characters across the `r` Young blocks. -/
noncomputable def spechtProdChar {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (σ : sizedYoungPermSubgroup lam) : ℂ :=
  ∏ j : Fin r,
    (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character
      (sizedYoungPermMulEquiv lam σ j)

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.spechtProdChar`. -/
theorem spechtProdChar_def {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (σ : sizedYoungPermSubgroup lam) :
    spechtProdChar lam σ =
      ∏ j : Fin r,
        (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character
          (sizedYoungPermMulEquiv lam σ j) := (rfl)

/-- Product of base-group characters evaluated on cycle words over all `σ`-orbits. -/
noncomputable def orbitProdChar {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (φ : Fin n → Fin r)
    (f : Fin n → G) (σ : Equiv.Perm (Fin n)) : ℂ :=
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :=
    Fintype.ofFinite _
  ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
    (E (φ (orbitBase σ O))).character
      (TauCeti.WreathProduct.cycleWord
        (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O))

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.orbitProdChar`. -/
theorem orbitProdChar_def {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (φ : Fin n → Fin r)
    (f : Fin n → G) (σ : Equiv.Perm (Fin n)) :
    orbitProdChar E φ f σ =
      let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :=
        Fintype.ofFinite _
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n),
        (E (φ (orbitBase σ O))).character
          (TauCeti.WreathProduct.cycleWord
            (⟨f, σ⟩ : TauCeti.WreathProduct G (Fin n)) (orbitBase σ O)) := (rfl)

/-- **Character formula for fixed-size Young parabolic representations**: the character of
`sizedParabolicFDRep E lam` factors as
`spechtProdChar lam σ * orbitProdChar E (sizedBlockLabel lam) f σ`. -/
theorem character_sizedParabolicFDRep {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (f : Fin n → G) (σ : sizedYoungPermSubgroup lam) :
    (sizedParabolicFDRep E lam).character
        ⟨⟨f, σ.val⟩, (mem_sizedYoungParabolic_iff lam ⟨f, σ.val⟩).mpr σ.property⟩ =
      spechtProdChar lam σ * orbitProdChar E (sizedBlockLabel lam) f σ.val := by
  classical
  let _ : ∀ j : Fin r, Fintype (MulAction.orbitRel.Quotient
      (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card)) :=
    fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n)) :=
    Fintype.ofFinite _
  let a : sizedYoungParabolic G lam :=
    ⟨⟨f, σ.val⟩, (mem_sizedYoungParabolic_iff lam ⟨f, σ.val⟩).mpr σ.property⟩
  have h1 : (sizedParabolicFDRep E lam).character a =
      ∏ j : Fin r, (homogeneousSpechtFDRep (E j) (lam.val j)).character
        (youngParabolicMulEquiv G lam.val (sizedYoungParabolicEquiv G lam a) j) := by
    rw [sizedParabolicFDRep, FDRep.character_actionRes, spechtKerberParabolicFDRep_def,
      FDRep.character_actionRes, character_piExternalTensorFDRep]
    rfl
  have ha_r : ((sizedYoungParabolicEquiv G lam a).val).right =
      Equiv.permCongrHom (finCongr lam.property.symm) σ.val := by
    change ((sizedWreathEquiv G lam).symm a.val).right = _
    rw [sizedWreathEquiv_symm_eq, TauCeti.WreathProduct.congr_right]
    rfl
  have hhom :
      (∏ j : Fin r, (homogeneousSpechtFDRep (E j) (lam.val j)).character
        (youngParabolicMulEquiv G lam.val (sizedYoungParabolicEquiv G lam a) j)) =
      ∏ j : Fin r,
        ((Representation.wreathTensor (E j).ρ (Fin (lam.val j).card)).character
            (youngParabolicMulEquiv G lam.val (sizedYoungParabolicEquiv G lam a) j) *
          (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character
            (youngPermSubgroupMulEquiv lam.val
              ⟨((sizedYoungParabolicEquiv G lam a).val).right,
                (mem_youngParabolic_iff lam.val ((sizedYoungParabolicEquiv G lam a).val)).mp
                  (sizedYoungParabolicEquiv G lam a).property⟩ j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [character_homogeneousSpechtFDRep, youngParabolicMulEquiv_apply_right]
  change (sizedParabolicFDRep E lam).character a = _
  rw [h1, hhom, Finset.prod_mul_distrib, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsub_eq : (⟨((sizedYoungParabolicEquiv G lam a).val).right,
        (mem_youngParabolic_iff lam.val ((sizedYoungParabolicEquiv G lam a).val)).mp
          (sizedYoungParabolicEquiv G lam a).property⟩ : youngPermSubgroup lam.val) =
        ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ :=
      Subtype.ext ha_r
    change (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character
        (youngPermSubgroupMulEquiv lam.val ⟨((sizedYoungParabolicEquiv G lam a).val).right,
          (mem_youngParabolic_iff lam.val ((sizedYoungParabolicEquiv G lam a).val)).mp
            (sizedYoungParabolicEquiv G lam a).property⟩ j) =
      (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character
        (youngPermSubgroupMulEquiv lam.val
          ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ j)
    rw [hsub_eq]
  · have hfactor_j (j : Fin r) :
        (Representation.wreathTensor (E j).ρ (Fin (lam.val j).card)).character
          (youngParabolicMulEquiv G lam.val (sizedYoungParabolicEquiv G lam a) j) =
        ∏ O_j : MulAction.orbitRel.Quotient
            (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card),
          (E (sizedBlockLabel lam (orbitBase σ.val
              (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩)))).character
            (TauCeti.WreathProduct.cycleWord
              (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n))
              (orbitBase σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩))) := by
      let a_j := youngParabolicMulEquiv G lam.val (sizedYoungParabolicEquiv G lam a) j
      have ha_right : a_j.right = sizedYoungPermMulEquiv lam σ j := by
        have hsub_eq : (⟨((sizedYoungParabolicEquiv G lam a).val).right,
            (mem_youngParabolic_iff lam.val ((sizedYoungParabolicEquiv G lam a).val)).mp
              (sizedYoungParabolicEquiv G lam a).property⟩ : youngPermSubgroup lam.val) =
            ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ :=
          Subtype.ext ha_r
        dsimp only [a_j]
        rw [youngParabolicMulEquiv_apply_right]
        change youngPermSubgroupMulEquiv lam.val ⟨((sizedYoungParabolicEquiv G lam a).val).right,
            (mem_youngParabolic_iff lam.val ((sizedYoungParabolicEquiv G lam a).val)).mp
              (sizedYoungParabolicEquiv G lam a).property⟩ j =
          youngPermSubgroupMulEquiv lam.val
            ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ j
        rw [hsub_eq]
      let _ : Fintype (MulAction.orbitRel.Quotient
          (Subgroup.zpowers a_j.right) (Fin (lam.val j).card)) :=
        Fintype.ofFinite _
      change (Representation.wreathTensor (E j).ρ (Fin (lam.val j).card)).character a_j = _
      rw [Representation.char_wreathTensor_eq_prod_rep _ _ a_j
        (fun O_j ↦ orbitBase a_j.right O_j) (fun O_j ↦ orbitBase_mem a_j.right O_j)]
      let eCast : MulAction.orbitRel.Quotient
            (Subgroup.zpowers a_j.right) (Fin (lam.val j).card) ≃
          MulAction.orbitRel.Quotient
            (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card) :=
        Equiv.cast (congrArg (fun τ ↦ MulAction.orbitRel.Quotient
          (Subgroup.zpowers τ) (Fin (lam.val j).card)) ha_right)
      refine (Fintype.prod_equiv eCast _
        (fun O_j ↦ (E j).character
          (TauCeti.WreathProduct.cycleWord a_j (orbitBase a_j.right (eCast.symm O_j))))
        (fun O_j ↦ by
          rw [eCast.symm_apply_apply]
          exact (FDRep.character_ρ (E j) _).symm)).trans ?_
      refine Finset.prod_congr rfl fun O_j _ ↦ ?_
      have heCast_symm :
          orbitBase a_j.right (eCast.symm O_j) =
            orbitBase (sizedYoungPermMulEquiv lam σ j) O_j := by
        have h1 : ∀ (τ₁ τ₂ : Equiv.Perm (Fin (lam.val j).card)) (hτ : τ₁ = τ₂)
            (O : MulAction.orbitRel.Quotient (Subgroup.zpowers τ₂) (Fin (lam.val j).card)),
            orbitBase τ₁ ((Equiv.cast (congrArg (fun τ ↦ MulAction.orbitRel.Quotient
              (Subgroup.zpowers τ) (Fin (lam.val j).card)) hτ)).symm O) = orbitBase τ₂ O := by
          rintro τ _ rfl O; rfl
        exact h1 a_j.right (sizedYoungPermMulEquiv lam σ j) ha_right O_j
      rw [heCast_symm]
      set x₀ := finCongr lam.property (blockSigmaEquiv lam.val
        ⟨j, orbitBase (sizedYoungPermMulEquiv lam σ j) O_j⟩)
      have hlbl :
          sizedBlockLabel lam (orbitBase σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩)) = j := by
        have hmem := orbitBase_mem σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩)
        obtain ⟨⟨_, z, rfl⟩, hz⟩ := MulAction.orbitRel_apply.mp
          (Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem))
        have hinv : ∀ (w : ℤ) (y : Fin n),
            sizedBlockLabel lam ((σ.val ^ w) y) = sizedBlockLabel lam y := by
          intro w y
          have hnat (m : ℕ) (y : Fin n) :
              sizedBlockLabel lam ((σ.val ^ m) y) = sizedBlockLabel lam y := by
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply,
                  (mem_sizedYoungPermSubgroup_iff lam σ.val).mp σ.property,
                ih]
          cases w with
          | ofNat m => exact hnat m y
          | negSucc m =>
            have hc := hnat (m + 1) ((σ.val ^ Int.negSucc m) y)
            have hcancel : (σ.val ^ (m + 1)) ((σ.val ^ Int.negSucc m) y) = y := by
              rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
              have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
              rw [h0, zpow_zero, Equiv.Perm.coe_one, id_eq]
            rwa [hcancel, eq_comm] at hc
        have hz' : (σ.val ^ z) x₀ = orbitBase σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩) := hz
        rw [← hz', hinv z x₀]
        simp [x₀, sizedBlockLabel]
      rw [hlbl]
      let e0 : (Σ i : Fin r, Fin (lam.val i).card) ≃ Fin n :=
        (blockSigmaEquiv lam.val).trans (finCongr lam.property)
      have hiter (m : ℕ) (k : Fin (lam.val j).card) :
          (σ.val ^ m) (e0 ⟨j, k⟩) = e0 ⟨j, (a_j.right ^ m) k⟩ := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          have hstep_m :
              σ.val (e0 ⟨j, (a_j.right ^ m) k⟩) = e0 ⟨j, a_j.right ((a_j.right ^ m) k)⟩ := by
            rw [ha_right]
            change σ.val ((finCongr lam.property) (blockSigmaEquiv lam.val
                ⟨j, ((sizedYoungPermMulEquiv lam σ j) ^ m) k⟩)) =
              (finCongr lam.property) (blockSigmaEquiv lam.val
                ⟨j, youngPermSubgroupMulEquiv lam.val
                  ⟨Equiv.permCongrHom (finCongr lam.property.symm) σ.val, σ.property⟩ j
                  (((sizedYoungPermMulEquiv lam σ j) ^ m) k)⟩)
            rw [blockSigmaEquiv_youngPermSubgroupMulEquiv]
            simp
          exact hstep_m
      have hcw_conj : ConjClasses.mk
          (TauCeti.WreathProduct.cycleWord (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n))
            (orbitBase σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩))) =
          ConjClasses.mk
            (TauCeti.WreathProduct.cycleWord a_j
              (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)) := by
        have hmem := orbitBase_mem σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩)
        change orbitBase σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩) ∈
          MulAction.orbit
            (Subgroup.zpowers (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n)).right) x₀ at hmem
        rw [mk_cycleWord_eq_of_mem_orbit (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n)) hmem]
        congr 1
        rw [TauCeti.WreathProduct.cycleWord_def, TauCeti.WreathProduct.cycleWord_def]
        have hcard_orb :
            Nat.card (MulAction.orbit
              (Subgroup.zpowers (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n)).right) x₀) =
            Nat.card (MulAction.orbit (Subgroup.zpowers a_j.right)
              (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)) := by
          have hx₀ : x₀ = e0 ⟨j, orbitBase (sizedYoungPermMulEquiv lam σ j) O_j⟩ := rfl
          have hy_fst (y : MulAction.orbit
              (Subgroup.zpowers (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n)).right) x₀) :
              (e0.symm y.val).1 = j := by
            obtain ⟨⟨_, z, rfl⟩, hy⟩ := y.property
            have hnat (m : ℕ) : (e0.symm ((σ.val ^ m) x₀)).1 = j := by
              rw [hx₀, hiter, e0.symm_apply_apply]
            cases z with
            | ofNat m =>
              exact (congrArg (fun u ↦ (e0.symm u).1) hy).symm.trans (hnat m)
            | negSucc m =>
              have hc : (e0.symm ((σ.val ^ (m + 1)) ((σ.val ^ Int.negSucc m) x₀))).1 = j := by
                rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
                  show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero,
                  Equiv.Perm.coe_one, id_eq, hx₀, e0.symm_apply_apply]
              have hstep (u : Fin n) : (e0.symm (σ.val u)).1 = (e0.symm u).1 := by
                have hlbl := (mem_sizedYoungPermSubgroup_iff lam σ.val).mp σ.property u
                simpa [sizedBlockLabel, blockLabel_def, e0] using hlbl
              have hsteps (m : ℕ) (u : Fin n) :
                  (e0.symm ((σ.val ^ m) u)).1 = (e0.symm u).1 := by
                induction m with
                | zero => rfl
                | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
              rw [hsteps] at hc
              exact (congrArg (fun u ↦ (e0.symm u).1) hy).symm.trans hc
          let eOrb : MulAction.orbit (Subgroup.zpowers a_j.right)
                (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j) ≃
              MulAction.orbit
                (Subgroup.zpowers (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n)).right) x₀ :=
            { toFun := fun y ↦ ⟨e0 ⟨j, y.val⟩, by
                obtain ⟨⟨_, z, rfl⟩, hy⟩ := y.property
                cases z with
                | ofNat m =>
                  refine ⟨⟨σ.val ^ m, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m⟩, ?_⟩
                  have hy' :
                      (a_j.right ^ m) (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j) = y.val := hy
                  change (σ.val ^ m) x₀ = e0 ⟨j, y.val⟩
                  rw [hx₀, hiter, hy']
                | negSucc m =>
                  refine ⟨⟨σ.val ^ Int.negSucc m, Subgroup.zpow_mem _
                      (Subgroup.mem_zpowers _) _⟩, ?_⟩
                  apply (σ.val ^ (m + 1)).injective
                  have hy' : (a_j.right ^ Int.negSucc m)
                      (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j) = y.val := hy
                  change (σ.val ^ (m + 1)) ((σ.val ^ Int.negSucc m) x₀) =
                      (σ.val ^ (m + 1)) (e0 ⟨j, y.val⟩)
                  rw [hx₀, hiter, ← hy', ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
                    show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero,
                    Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
                    show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero,
                    Equiv.Perm.coe_one, id_eq]⟩
              invFun := fun y ↦
                ⟨finCastOfEq (congrArg (fun i ↦ (lam.val i).card) (hy_fst y)) (e0.symm y.val).2, by
                  obtain ⟨⟨_, z, rfl⟩, hy⟩ := y.property
                  cases z with
                  | ofNat m =>
                    refine ⟨⟨a_j.right ^ m, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m⟩, ?_⟩
                    apply Fin.ext
                    change ((a_j.right ^ m)
                        (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)).val =
                      (finCastOfEq _ (e0.symm y.val).2).val
                    simp only [finCastOfEq]
                    have hy' : y.val = e0 ⟨j, (a_j.right ^ m)
                        (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)⟩ :=
                      hy.symm.trans (hx₀ ▸ hiter m _)
                    rw [hy', e0.symm_apply_apply]
                  | negSucc m =>
                    refine ⟨⟨a_j.right ^ Int.negSucc m,
                      Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩, ?_⟩
                    apply (a_j.right ^ (m + 1)).injective
                    change (a_j.right ^ (m + 1))
                        ((a_j.right ^ Int.negSucc m)
                          (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)) =
                      (a_j.right ^ (m + 1)) _
                    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
                      show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero,
                      Equiv.Perm.coe_one, id_eq]
                    have hy0 : (σ.val ^ Int.negSucc m) x₀ = y.val := hy
                    have hy' : (σ.val ^ (m + 1)) y.val = x₀ := by
                      rw [← hy0, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
                        show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero,
                        Equiv.Perm.coe_one, id_eq]
                    have hkey : e0 ⟨j, (a_j.right ^ (m + 1))
                        (finCastOfEq (congrArg (fun i ↦ (lam.val i).card) (hy_fst y))
                          (e0.symm y.val).2)⟩ = (σ.val ^ (m + 1)) y.val := by
                      rw [← hiter, sigmaMk_finCastOfEq (fun i ↦ (lam.val i).card)
                        (e0.symm y.val) (hy_fst y), e0.apply_symm_apply]
                    exact eq_of_heq
                      (Sigma.mk.inj_iff.mp (e0.injective (hkey.trans hy').symm)).2⟩
              left_inv := fun k ↦ Subtype.ext (Fin.ext (by
                dsimp only [finCastOfEq]
                exact congrArg (fun p : Σ i : Fin r, Fin (lam.val i).card ↦ (p.2 : ℕ))
                  (e0.symm_apply_apply ⟨j, k.val⟩)))
              right_inv := fun y ↦ Subtype.ext (by
                dsimp only
                rw [sigmaMk_finCastOfEq (fun i ↦ (lam.val i).card) (e0.symm y.val) (hy_fst y),
                  e0.apply_symm_apply]) }
          exact Nat.card_congr eOrb.symm
        rw [hcard_orb]
        congr 2
        ext m
        change f ((σ.val ^ m) (e0 ⟨j, orbitBase (sizedYoungPermMulEquiv lam σ j) O_j⟩)) =
          a_j.left ((a_j.right ^ m) (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j))
        rw [hiter]
        dsimp only [a_j]
        rw [youngParabolicMulEquiv_apply_left]
        change f (finCongr lam.property (blockSigmaEquiv lam.val
            ⟨j, (a_j.right ^ m) (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)⟩)) =
          ((sizedWreathEquiv G lam).symm a.val).left (blockSigmaEquiv lam.val
            ⟨j, (a_j.right ^ m) (orbitBase (sizedYoungPermMulEquiv lam σ j) O_j)⟩)
        rw [sizedWreathEquiv_symm_eq, TauCeti.WreathProduct.congr_left]
        rfl
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcw_conj)
      rw [← hc]
      exact (E j).char_conj _ c
    have hprod_eq :
        (∏ j : Fin r, (Representation.wreathTensor (E j).ρ (Fin (lam.val j).card)).character
          (youngParabolicMulEquiv G lam.val (sizedYoungParabolicEquiv G lam a) j)) =
        ∏ j : Fin r, ∏ O_j : MulAction.orbitRel.Quotient
            (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card),
          (E (sizedBlockLabel lam (orbitBase σ.val
              (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩)))).character
            (TauCeti.WreathProduct.cycleWord
              (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n))
              (orbitBase σ.val (sizedOrbitSigmaEquiv lam σ ⟨j, O_j⟩))) :=
      Finset.prod_congr rfl fun j _ ↦ hfactor_j j
    rw [hprod_eq, ← Fintype.prod_sigma (fun p : Σ j : Fin r, MulAction.orbitRel.Quotient
        (Subgroup.zpowers (sizedYoungPermMulEquiv lam σ j)) (Fin (lam.val j).card) ↦
      (E (sizedBlockLabel lam (orbitBase σ.val (sizedOrbitSigmaEquiv lam σ p)))).character
        (TauCeti.WreathProduct.cycleWord
          (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n))
          (orbitBase σ.val (sizedOrbitSigmaEquiv lam σ p))))]
    exact Fintype.prod_equiv (sizedOrbitSigmaEquiv lam σ) _ _ fun _ ↦ rfl

end Orthogonality

end RepresentationTheory.WreathProduct

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.WreathProduct

/-- Compat shim for `RepresentationTheory.WreathProduct.sum_prod_character_eq_ite`. -/
alias sum_prod_character_eq_ite :=
  RepresentationTheory.WreathProduct.sum_prod_character_eq_ite

/-- Compat shim for `RepresentationTheory.WreathProduct.orbitBase`. -/
noncomputable abbrev orbitBase {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) : Fin n :=
  RepresentationTheory.WreathProduct.orbitBase σ O

/-- Compat shim for `RepresentationTheory.WreathProduct.orbitBase_mem`. -/
alias orbitBase_mem := RepresentationTheory.WreathProduct.orbitBase_mem

/-- Compat shim for `RepresentationTheory.WreathProduct.orbit_eq_orbit_orbitBase`. -/
alias orbit_eq_orbit_orbitBase :=
  RepresentationTheory.WreathProduct.orbit_eq_orbit_orbitBase

/-- Compat shim for `RepresentationTheory.WreathProduct.avg_prod_orbit_char_cycleWord`. -/
alias avg_prod_orbit_char_cycleWord :=
  RepresentationTheory.WreathProduct.avg_prod_orbit_char_cycleWord

/-- Compat shim for `RepresentationTheory.WreathProduct.sizedBlockLabel`. -/
abbrev sizedBlockLabel {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) (x : Fin n) : Fin r :=
  RepresentationTheory.WreathProduct.sizedBlockLabel lam x

/-- Compat shim for `RepresentationTheory.WreathProduct.sizedBlockLabel_def`. -/
alias sizedBlockLabel_def := RepresentationTheory.WreathProduct.sizedBlockLabel_def

/-- Compat shim for `RepresentationTheory.WreathProduct.sizedYoungPermSubgroup`. -/
abbrev sizedYoungPermSubgroup {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Subgroup (Equiv.Perm (Fin n)) :=
  RepresentationTheory.WreathProduct.sizedYoungPermSubgroup lam

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_sizedYoungPermSubgroup_iff`. -/
alias mem_sizedYoungPermSubgroup_iff :=
  RepresentationTheory.WreathProduct.mem_sizedYoungPermSubgroup_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.sizedYoungPermMulEquiv`. -/
abbrev sizedYoungPermMulEquiv {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    sizedYoungPermSubgroup lam ≃* ∀ j : Fin r, Equiv.Perm (Fin (lam.val j).card) :=
  RepresentationTheory.WreathProduct.sizedYoungPermMulEquiv lam

/-- Compat shim for
`RepresentationTheory.WreathProduct.blockSigmaEquiv_sizedYoungPermMulEquiv`. -/
alias blockSigmaEquiv_sizedYoungPermMulEquiv :=
  RepresentationTheory.WreathProduct.blockSigmaEquiv_sizedYoungPermMulEquiv

/-- Compat shim for `RepresentationTheory.WreathProduct.sizedYoungParabolic`. -/
abbrev sizedYoungParabolic (G : Type*) [Group G] {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Subgroup (TauCeti.WreathProduct G (Fin n)) :=
  RepresentationTheory.WreathProduct.sizedYoungParabolic G lam

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_sizedYoungParabolic_iff`. -/
alias mem_sizedYoungParabolic_iff :=
  RepresentationTheory.WreathProduct.mem_sizedYoungParabolic_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.sizedParabolicFDRep`. -/
noncomputable abbrev sizedParabolicFDRep {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    FDRep ℂ (sizedYoungParabolic G lam) :=
  RepresentationTheory.WreathProduct.sizedParabolicFDRep E lam

/-- Compat shim for `RepresentationTheory.WreathProduct.natCard_sizedYoungParabolic`. -/
alias natCard_sizedYoungParabolic :=
  RepresentationTheory.WreathProduct.natCard_sizedYoungParabolic

/-- Compat shim for `RepresentationTheory.WreathProduct.card_blockLabel_fiber`. -/
alias card_blockLabel_fiber := RepresentationTheory.WreathProduct.card_blockLabel_fiber

/-- Compat shim for
`RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize_eq_ind`. -/
alias character_spechtKerberFDRepOfSize_eq_ind :=
  RepresentationTheory.WreathProduct.character_spechtKerberFDRepOfSize_eq_ind

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtProdChar`. -/
noncomputable abbrev spechtProdChar {r n : ℕ}
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    (σ : sizedYoungPermSubgroup lam) : ℂ :=
  RepresentationTheory.WreathProduct.spechtProdChar lam σ

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtProdChar_def`. -/
alias spechtProdChar_def := RepresentationTheory.WreathProduct.spechtProdChar_def

/-- Compat shim for `RepresentationTheory.WreathProduct.orbitProdChar`. -/
noncomputable abbrev orbitProdChar {G : Type*} [Group G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) (φ : Fin n → Fin r)
    (f : Fin n → G) (σ : Equiv.Perm (Fin n)) : ℂ :=
  RepresentationTheory.WreathProduct.orbitProdChar E φ f σ

/-- Compat shim for `RepresentationTheory.WreathProduct.orbitProdChar_def`. -/
alias orbitProdChar_def := RepresentationTheory.WreathProduct.orbitProdChar_def

/-- Compat shim for `RepresentationTheory.WreathProduct.character_sizedParabolicFDRep`. -/
alias character_sizedParabolicFDRep :=
  RepresentationTheory.WreathProduct.character_sizedParabolicFDRep

end TauCeti.WreathProduct
