module

public import PaperLib.GroupTheory.Braid.ArtinFaithfulness

import PaperLib.GroupTheory.FreeGroup.SubgroupDevissage
import Mathlib.Tactic.Group

/-!
# Inner Automorphisms in the Artin Image and Centers of Braid and Pure Braid Groups

Building on Emil Artin's faithfulness theorem (`TauCeti.BraidGroup.artinRep_injective`) and the
full-twist inner-conjugation formula (`TauCeti.BraidGroup.artinRep_fullTwist`), this module
establishes Chow's complete classification of the centers of the Artin braid groups `BraidGroup n`
and pure braid subgroups `pureSubgroup n`, together with the cyclic kernel of the semidirect
representation `chiHom n`:

1. **Boundary monodromy centralizer and free-group center**: for `n ≥ 2`, the centralizer of the
   ordered boundary monodromy word `orderedGenProd n` in `FreeGroup (Fin n)` is the infinite cyclic
   subgroup `Subgroup.zpowers (orderedGenProd n)` (`commute_orderedGenProd_iff_mem_zpowers`,
   `centralizer_singleton_orderedGenProd`), and `FreeGroup (Fin n)` has trivial center
   (`center_freeGroup_eq_bot`, `eq_one_of_mulAut_conj_eq_one_freeGroup`).
2. **Inner automorphisms in `im(artinRep)`**: for `n ≥ 2`, a braid `b : BraidGroup n` acts on
   `FreeGroup (Fin n)` by an inner automorphism under `artinRep n` if and only if
   `b ∈ Subgroup.zpowers (fullTwist n)` (`exists_artinRep_eq_conj_iff_mem_zpowers_fullTwist`).
3. **Recursive combing of `fullTwist` and Chow's center theorem**: for every `m : ℕ`,
   `fullTwist (m + 1) = mixedBraidHom m ⟨(orderedGenProd m)⁻¹, fullTwist m⟩`
   (`fullTwist_succ_eq_mixedBraidHom`);
   `Subgroup.center (BraidGroup 2) = Subgroup.zpowers (sigma 0)` (`center_braidGroup_two`);
   `Subgroup.center (BraidGroup n) = Subgroup.zpowers (fullTwist n)` for
   `n ≥ 3` (`center_eq_zpowers_fullTwist`) and `n ≤ 1` (`center_eq_zpowers_fullTwist_of_le_one`);
   and `Subgroup.center (pureSubgroup n) = Subgroup.zpowers (pureFullTwist n)` for every `n : ℕ`
   (`center_pureSubgroup_eq_zpowers`, with infinite order `orderOf_pureFullTwist` for `n ≥ 2`).
4. **Kernel of the semidirect representation `chiHom`**: for every `n : ℕ`,
   `(chiHom n).ker = Subgroup.zpowers (circularZeta n ^ n) =
   Subgroup.zpowers ⟨(orderedGenProd n)⁻¹, fullTwist n⟩`
   (`ker_chiHom_eq_zpowers_circularZeta_pow`, `ker_chiHom_eq_zpowers_orderedGenProd_inv_fullTwist`).

## Main declarations

- `TauCeti.BraidGroup.commute_orderedGenProd_iff_mem_zpowers`,
  `TauCeti.BraidGroup.centralizer_singleton_orderedGenProd`,
  `TauCeti.BraidGroup.center_freeGroup_eq_bot`,
  `TauCeti.BraidGroup.eq_one_of_mulAut_conj_eq_one_freeGroup`: cyclic centralizer of
  `orderedGenProd n` and trivial center of `FreeGroup (Fin n)` for `n ≥ 2`.
- `TauCeti.BraidGroup.exists_artinRep_eq_conj_iff_mem_zpowers_fullTwist`: characterization of inner
  automorphisms in the image of `artinRep n` (`n ≥ 2`).
- `TauCeti.BraidGroup.fullTwist_succ_eq_mixedBraidHom`,
  `TauCeti.BraidGroup.fullTwist_succ_eq_pureLastHom_mul_castSuccHom`,
  `TauCeti.BraidGroup.center_braidGroup_two`, `TauCeti.BraidGroup.center_eq_zpowers_fullTwist`,
  `TauCeti.BraidGroup.center_eq_zpowers_fullTwist_of_le_one`,
  `TauCeti.BraidGroup.pureFullTwist`, `TauCeti.BraidGroup.orderOf_pureFullTwist`,
  `TauCeti.BraidGroup.center_pureSubgroup_eq_zpowers`: recursive combing of `fullTwist` and
  centers of `BraidGroup n` and `pureSubgroup n`.
- `TauCeti.BraidGroup.ker_chiHom_eq_zpowers_circularZeta_pow`,
  `TauCeti.BraidGroup.ker_chiHom_eq_zpowers_orderedGenProd_inv_fullTwist`: cyclic kernel of
  `chiHom n`.
-/

public section

namespace TauCeti.BraidGroup

/-! ### 1. Boundary Monodromy Centralizer and Trivial Free-Group Center -/

section BoundaryMonodromyCentralizer

/-- For `n ≥ 2`, an element `c : FreeGroup (Fin n)` commutes with `orderedGenProd n` if and only if
`c` lies in `Subgroup.zpowers (orderedGenProd n)`. -/
theorem commute_orderedGenProd_iff_mem_zpowers {n : ℕ} (hn : 2 ≤ n) (c : FreeGroup (Fin n)) :
    Commute c (orderedGenProd n) ↔ c ∈ Subgroup.zpowers (orderedGenProd n) := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rcases n with _ | _ | m
    · omega
    · omega
    · let f : Fin (m + 2) → FreeGroup (Fin (m + 2)) :=
        Fin.lastCases (orderedGenProd (m + 2)) (fun j ↦ FreeGroup.of j.castSucc)
      let g : Fin (m + 2) → FreeGroup (Fin (m + 2)) :=
        Fin.lastCases ((FreeGroup.map Fin.castSucc (orderedGenProd (m + 1)))⁻¹ *
          FreeGroup.of (Fin.last (m + 1))) (fun j ↦ FreeGroup.of j.castSucc)
      let e : FreeGroup (Fin (m + 2)) ≃* FreeGroup (Fin (m + 2)) :=
        MonoidHom.toMulEquiv (FreeGroup.lift f) (FreeGroup.lift g)
          (by
            refine FreeGroup.ext_hom _ _ fun k ↦ ?_
            refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
              have hf : f (Fin.last (m + 1)) = orderedGenProd (m + 2) := by simp [f]
              rw [hf, orderedGenProd_succ_castSucc, map_mul]
              have hmap : (FreeGroup.lift g).comp (FreeGroup.map Fin.castSucc) =
                  FreeGroup.map Fin.castSucc :=
                FreeGroup.ext_hom _ _ fun i ↦ by simp [g]
              have h1 : FreeGroup.lift g
                  (FreeGroup.map Fin.castSucc (orderedGenProd (m + 1))) =
                  FreeGroup.map Fin.castSucc (orderedGenProd (m + 1)) :=
                DFunLike.congr_fun hmap (orderedGenProd (m + 1))
              rw [h1, FreeGroup.lift_apply_of]
              simp only [g, Fin.lastCases_last]
              group
            · simp [f, g])
          (by
            refine FreeGroup.ext_hom _ _ fun k ↦ ?_
            refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
              have hg : g (Fin.last (m + 1)) =
                  (FreeGroup.map Fin.castSucc (orderedGenProd (m + 1)))⁻¹ *
                    FreeGroup.of (Fin.last (m + 1)) := by simp [g]
              rw [hg, map_mul, map_inv, FreeGroup.lift_apply_of]
              have hmap : (FreeGroup.lift f).comp (FreeGroup.map Fin.castSucc) =
                  FreeGroup.map Fin.castSucc :=
                FreeGroup.ext_hom _ _ fun i ↦ by simp [f]
              have h1 : FreeGroup.lift f
                  (FreeGroup.map Fin.castSucc (orderedGenProd (m + 1))) =
                  FreeGroup.map Fin.castSucc (orderedGenProd (m + 1)) :=
                DFunLike.congr_fun hmap (orderedGenProd (m + 1))
              rw [h1]
              simp only [f, Fin.lastCases_last, orderedGenProd_succ_castSucc]
              group
            · simp [f, g])
      have he_last : e (FreeGroup.of (Fin.last (m + 1))) = orderedGenProd (m + 2) := by
        simp [e, f]
      have hcomm_symm : Commute (e.symm c) (FreeGroup.of (Fin.last (m + 1))) := by
        rw [commute_iff_eq]
        apply e.injective
        simp only [map_mul, MulEquiv.apply_symm_apply, he_last]
        exact hc.eq
      obtain ⟨k, hk⟩ := (FreeGroup.commute_of_iff_exists_zpow (Fin.last (m + 1)) (e.symm c)).mp
        hcomm_symm
      refine ⟨k, ?_⟩
      calc
        orderedGenProd (m + 2) ^ k = e (FreeGroup.of (Fin.last (m + 1)) ^ k) := by
          rw [map_zpow, he_last]
        _ = e (e.symm c) := by rw [hk]
        _ = c := e.apply_symm_apply c
  · rintro ⟨m, rfl⟩
    exact Commute.zpow_left rfl m

/-- For `n ≥ 2`, the centralizer of `{orderedGenProd n}` in `FreeGroup (Fin n)` is the cyclic
subgroup `Subgroup.zpowers (orderedGenProd n)`. -/
theorem centralizer_singleton_orderedGenProd {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.centralizer ({orderedGenProd n} : Set (FreeGroup (Fin n))) =
      Subgroup.zpowers (orderedGenProd n) := by
  ext c
  rw [Subgroup.mem_centralizer_singleton_iff, commute_orderedGenProd_iff_mem_zpowers hn]

/-- For `n ≥ 2`, the center of `FreeGroup (Fin n)` is trivial. -/
theorem center_freeGroup_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.center (FreeGroup (Fin n)) = ⊥ := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact FreeGroup.center_eq_bot_of_nontrivial

/-- For `n ≥ 2`, any `c : FreeGroup (Fin n)` whose inner conjugation automorphism `MulAut.conj c`
is trivial equals `1`. -/
theorem eq_one_of_mulAut_conj_eq_one_freeGroup {n : ℕ} (hn : 2 ≤ n) {c : FreeGroup (Fin n)}
    (hc : MulAut.conj c = 1) : c = 1 := by
  have hmem : c ∈ Subgroup.center (FreeGroup (Fin n)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := congrArg (fun φ : MulAut (FreeGroup (Fin n)) ↦ φ g) hc
    simp only [MulAut.conj_apply, MulAut.one_apply] at hg
    calc
      g * c = (c * g * c⁻¹) * c := by rw [hg]
      _ = c * g := by group
  rwa [center_freeGroup_eq_bot hn, Subgroup.mem_bot] at hmem

end BoundaryMonodromyCentralizer

/-! ### 2. Inner Automorphisms in the Image of `artinRep` -/

section InnerAutomorphismsInArtinImage

private lemma pureLastGen_one_zero :
    pureLastGen (0 : Fin 1) = (sigma (0 : Fin (2 - 1)) ^ 2)⁻¹ := by
  rw [pureLastGen_def, pureBraidGen_of_succ (by decide) rfl]
  rfl

/-- For `n ≥ 2`, a braid `b : BraidGroup n` maps under `artinRep n` to an inner automorphism of
`FreeGroup (Fin n)` if and only if `b` belongs to `Subgroup.zpowers (fullTwist n)`. -/
theorem exists_artinRep_eq_conj_iff_mem_zpowers_fullTwist {n : ℕ} (hn : 2 ≤ n)
    (b : BraidGroup n) :
    (∃ c : FreeGroup (Fin n), artinRep n b = MulAut.conj c) ↔
      b ∈ Subgroup.zpowers (fullTwist n) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · have hcomm_prod : Commute c (orderedGenProd n) := by
      have hfix : (MulAut.conj c) (orderedGenProd n) = orderedGenProd n := by
        rw [← hc, artinRep_orderedGenProd]
      rw [MulAut.conj_apply] at hfix
      rw [commute_iff_eq]
      calc
        c * orderedGenProd n = (c * orderedGenProd n * c⁻¹) * c := by group
        _ = orderedGenProd n * c := by rw [hfix]
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      ((commute_orderedGenProd_iff_mem_zpowers hn c).mp hcomm_prod)
    set b' : BraidGroup n := b * (fullTwist n ^ m)⁻¹
    have hb'_artin : artinRep n b' = 1 := by
      simp only [b', map_mul, map_inv, hc, artinRep_fullTwist_zpow, mul_inv_cancel]
    have hb'_one : b' = 1 :=
      artinRep_injective n (hb'_artin.trans (map_one _).symm)
    have hb_eq : b = fullTwist n ^ m := mul_inv_eq_one.mp hb'_one
    exact ⟨m, hb_eq.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨orderedGenProd n ^ m, artinRep_fullTwist_zpow n m⟩

end InnerAutomorphismsInArtinImage

/-! ### 3. Recursive Combing of `fullTwist`, Chow's Center Theorem, and `ker(chiHom)` -/

section CentersAndKerChiHom

/-- Integer powers of `⟨(orderedGenProd m)⁻¹, fullTwist m⟩` in
`FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m` act coordinatewise as
`⟨orderedGenProd m ^ (-r), fullTwist m ^ r⟩`. -/
theorem zpow_orderedGenProd_inv_fullTwist (m : ℕ) (r : ℤ) :
    (⟨(orderedGenProd m)⁻¹, fullTwist m⟩ :
        FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m) ^ r =
      ⟨orderedGenProd m ^ (-r), fullTwist m ^ r⟩ := by
  let φ : Multiplicative ℤ →* FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m :=
    { toFun := fun k ↦
        ⟨orderedGenProd m ^ (-Multiplicative.toAdd k), fullTwist m ^ Multiplicative.toAdd k⟩
      map_one' := SemidirectProduct.ext (by simp) (by simp)
      map_mul' := fun a b ↦ by
        refine SemidirectProduct.ext ?_ ?_
        · simp only [toAdd_mul, neg_add, zpow_add, SemidirectProduct.mul_left,
            artinRep_fullTwist_zpow, MulAut.conj_apply]
          group
        · exact zpow_add (fullTwist m) (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  have hφ1 : φ (Multiplicative.ofAdd 1) = ⟨(orderedGenProd m)⁻¹, fullTwist m⟩ :=
    SemidirectProduct.ext (by simp [φ]) (by simp [φ])
  have hφr : φ (Multiplicative.ofAdd 1 ^ r) =
      (⟨(orderedGenProd m)⁻¹, fullTwist m⟩ :
        FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m) ^ r := by
    rw [φ.map_zpow, hφ1]
  have hend : φ (Multiplicative.ofAdd 1 ^ r) = ⟨orderedGenProd m ^ (-r), fullTwist m ^ r⟩ := by
    refine SemidirectProduct.ext ?_ ?_
    · change orderedGenProd m ^ (-Multiplicative.toAdd (Multiplicative.ofAdd 1 ^ r)) =
        orderedGenProd m ^ (-r)
      rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
    · change fullTwist m ^ Multiplicative.toAdd (Multiplicative.ofAdd 1 ^ r) = fullTwist m ^ r
      rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
  exact hφr.symm.trans hend

/-- Applying `pureLastHom m` to `orderedGenProd m` yields Artin exponent sum `ofAdd (-2 * m)` in
`BraidGroup (m + 1)`. -/
theorem exponentSum_pureLastHom_orderedGenProd (m : ℕ) :
    ArtinGroup.exponentSum _ (pureLastHom m (orderedGenProd m)) =
      Multiplicative.ofAdd (-2 * (m : ℤ)) := by
  induction m with
  | zero =>
    rw [orderedGenProd_zero, map_one, map_one]
    rfl
  | succ k ih =>
    have hmap : ∀ w : FreeGroup (Fin k),
        ArtinGroup.exponentSum _ (pureLastHom (k + 1) (FreeGroup.map Fin.castSucc w)) =
          ArtinGroup.exponentSum _ (pureLastHom k w) := by
      intro w
      induction w using FreeGroup.induction_on with
      | one => simp
      | of i =>
        simp only [FreeGroup.map.of, pureLastHom_of, pureLastGen_def, map_inv,
          exponentSum_pureBraidGen]
      | inv_of i hi => simp only [map_inv, hi]
      | mul u v hu hv => simp only [map_mul, hu, hv]
    rw [orderedGenProd_succ_castSucc, map_mul, map_mul, hmap, ih, pureLastHom_of,
      pureLastGen_def, map_inv, exponentSum_pureBraidGen, ← ofAdd_neg, ← ofAdd_add]
    congr 1
    push_cast
    ring

private lemma mixedBraidHom_eq_zpow_of_comm_pureLastHom {m : ℕ} (hm2 : 2 ≤ m)
    (x : FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m)
    (hcomm : ∀ u : FreeGroup (Fin m),
      mixedBraidHom m x * pureLastHom m u = pureLastHom m u * mixedBraidHom m x) :
    ∃ k : ℤ, x = ⟨orderedGenProd m ^ (-k), fullTwist m ^ k⟩ := by
  have hconj_pure : ∀ u : FreeGroup (Fin m),
      artinRep m x.right u = (x.left)⁻¹ * u * x.left := by
    intro u
    have hc := hcomm u
    have hx_mk : x = ⟨x.left, x.right⟩ := rfl
    rw [hx_mk, mixedBraidHom_mk] at hc
    have h1 : castSuccHom m x.right * pureLastHom m u * (castSuccHom m x.right)⁻¹ =
        (pureLastHom m x.left)⁻¹ * pureLastHom m u * pureLastHom m x.left := by
      calc
        castSuccHom m x.right * pureLastHom m u * (castSuccHom m x.right)⁻¹ =
            (pureLastHom m x.left)⁻¹ *
              ((pureLastHom m x.left * castSuccHom m x.right) * pureLastHom m u) *
              (castSuccHom m x.right)⁻¹ := by group
        _ = (pureLastHom m x.left)⁻¹ *
              (pureLastHom m u * (pureLastHom m x.left * castSuccHom m x.right)) *
              (castSuccHom m x.right)⁻¹ := by rw [hc]
        _ = (pureLastHom m x.left)⁻¹ * pureLastHom m u * pureLastHom m x.left := by group
    rw [castSuccHom_mul_pureLastHom_mul_inv, ← map_inv, ← map_mul, ← map_mul] at h1
    exact pureLastHom_injective m h1
  have hright_conj : artinRep m x.right = MulAut.conj (x.left)⁻¹ := by
    ext u
    simpa [MulAut.conj_apply] using hconj_pure u
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    ((exists_artinRep_eq_conj_iff_mem_zpowers_fullTwist hm2 x.right).mp
      ⟨(x.left)⁻¹, hright_conj⟩)
  have hconj_eq : MulAut.conj (orderedGenProd m ^ k) = MulAut.conj (x.left)⁻¹ := by
    rw [← artinRep_fullTwist_zpow, hk, hright_conj]
  have hprod_one : MulAut.conj ((orderedGenProd m ^ k)⁻¹ * (x.left)⁻¹) = 1 := by
    rw [map_mul, map_inv, hconj_eq, inv_mul_cancel]
  have hleft_eq : x.left = orderedGenProd m ^ (-k) := by
    have hone := eq_one_of_mulAut_conj_eq_one_freeGroup hm2 hprod_one
    have hinv_eq : (x.left)⁻¹ = orderedGenProd m ^ k := (inv_mul_eq_one.mp hone).symm
    calc
      x.left = ((x.left)⁻¹)⁻¹ := (inv_inv x.left).symm
      _ = (orderedGenProd m ^ k)⁻¹ := by rw [hinv_eq]
      _ = orderedGenProd m ^ (-k) := (zpow_neg (orderedGenProd m) k).symm
  exact ⟨k, SemidirectProduct.ext hleft_eq hk.symm⟩

/-- Recursive combing factorization of `fullTwist (m + 1)` via `mixedBraidHom m`:
`fullTwist (m + 1) = mixedBraidHom m ⟨(orderedGenProd m)⁻¹, fullTwist m⟩`. -/
theorem fullTwist_succ_eq_mixedBraidHom (m : ℕ) :
    fullTwist (m + 1) = mixedBraidHom m ⟨(orderedGenProd m)⁻¹, fullTwist m⟩ := by
  rcases m with _ | r
  · exact eq_one_of_le_one le_rfl _ |>.trans (eq_one_of_le_one le_rfl _).symm
  · rcases r with _ | s
    · rw [mixedBraidHom_mk, orderedGenProd_one, fullTwist_one, map_one, mul_one, map_inv,
        pureLastHom_of, pureLastGen_one_zero, inv_inv, fullTwist_two]
    · set M := s + 2
      have hM2 : 2 ≤ M := by omega
      obtain ⟨xft, hxft⟩ :=
        pureSubgroup_le_range_mixedBraidHom M (fullTwist_mem_pureSubgroup (M + 1))
      have hcomm_ft : ∀ u : FreeGroup (Fin M),
          mixedBraidHom M xft * pureLastHom M u = pureLastHom M u * mixedBraidHom M xft := by
        intro u
        rw [hxft]
        exact (Subgroup.mem_center_iff.mp (fullTwist_mem_center (M + 1)) (pureLastHom M u)).symm
      obtain ⟨kft, hkft⟩ := mixedBraidHom_eq_zpow_of_comm_pureLastHom hM2 xft hcomm_ft
      have hwrithe_ft : Multiplicative.toAdd (ArtinGroup.exponentSum _
          (mixedBraidHom M ⟨orderedGenProd M ^ (-kft), fullTwist M ^ kft⟩)) =
          2 * (Nat.choose (M + 1) 2 : ℤ) := by
        rw [← hkft, hxft, exponentSum_fullTwist, toAdd_ofAdd]
      have hwrithe_z0 : Multiplicative.toAdd (ArtinGroup.exponentSum _
          (mixedBraidHom M ⟨(orderedGenProd M)⁻¹, fullTwist M⟩)) =
          2 * (Nat.choose (M + 1) 2 : ℤ) := by
        rw [mixedBraidHom_mk, map_mul, map_inv, map_inv, toAdd_mul, toAdd_inv,
          exponentSum_castSuccHom, exponentSum_fullTwist, exponentSum_pureLastHom_orderedGenProd,
          toAdd_ofAdd, toAdd_ofAdd]
        have hchoose : (Nat.choose (M + 1) 2 : ℤ) = (Nat.choose M 2 : ℤ) + (M : ℤ) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
        rw [hchoose]
        ring
      have hkft_one : kft = 1 := by
        have hw1 : Multiplicative.toAdd (ArtinGroup.exponentSum _
            (mixedBraidHom M ⟨orderedGenProd M ^ (-kft), fullTwist M ^ kft⟩)) =
            kft * (2 * (Nat.choose (M + 1) 2 : ℤ)) := by
          rw [← zpow_orderedGenProd_inv_fullTwist M kft, map_zpow, map_zpow, toAdd_zpow,
            hwrithe_z0, smul_eq_mul]
        rw [hw1] at hwrithe_ft
        have hc : 0 < Nat.choose (M + 1) 2 := Nat.choose_pos (by omega)
        have hpos : (0 : ℤ) < 2 * (Nat.choose (M + 1) 2 : ℤ) := by omega
        exact mul_right_cancel₀ hpos.ne' (hwrithe_ft.trans (one_mul _).symm)
      subst hkft_one
      rw [← hxft, hkft]
      simp

/-- Expanded recursive combing factorization of `fullTwist (m + 1)`:
`fullTwist (m + 1) = pureLastHom m (orderedGenProd m)⁻¹ * castSuccHom m (fullTwist m)`. -/
theorem fullTwist_succ_eq_pureLastHom_mul_castSuccHom (m : ℕ) :
    fullTwist (m + 1) = pureLastHom m (orderedGenProd m)⁻¹ * castSuccHom m (fullTwist m) := by
  rw [fullTwist_succ_eq_mixedBraidHom, mixedBraidHom_mk]

private lemma braidGroup_two_mem_zpowers (b : BraidGroup 2) :
    b ∈ Subgroup.zpowers (sigma (0 : Fin (2 - 1))) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd (twoMulEquiv b), ?_⟩
  rw [← twoMulEquiv_symm_apply, twoMulEquiv.symm_apply_apply]

/-- On two strands, `BraidGroup 2` is the infinite cyclic group generated by `sigma 0`, so its
center equals `Subgroup.zpowers (sigma 0)`. -/
theorem center_braidGroup_two :
    Subgroup.center (BraidGroup 2) = Subgroup.zpowers (sigma 0) := by
  refine le_antisymm (fun b _ ↦ braidGroup_two_mem_zpowers b) (Subgroup.zpowers_le.mpr ?_)
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (braidGroup_two_mem_zpowers g)
  exact (Commute.refl (sigma (0 : Fin (2 - 1)))).zpow_left k

/-- On two strands, `BraidGroup 2` is abelian, so `Subgroup.center (BraidGroup 2) = ⊤`. -/
theorem center_braidGroup_two_eq_top : Subgroup.center (BraidGroup 2) = ⊤ := by
  rw [eq_top_iff, center_braidGroup_two]
  intro b _
  exact braidGroup_two_mem_zpowers b

/-- On at most one strand (`n ≤ 1`), `BraidGroup n` is trivial, so its center equals
`Subgroup.zpowers (fullTwist n)` (`= ⊥`). -/
theorem center_eq_zpowers_fullTwist_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (fullTwist n) := by
  have : Subsingleton (BraidGroup n) := subsingleton_of_le_one hn
  ext b
  rw [Subsingleton.elim b 1]
  simp only [one_mem]

/-- **Chow's Center Theorem** for Artin braid groups (`n ≥ 3`): the center of `BraidGroup n` is the
infinite cyclic subgroup generated by `fullTwist n`. -/
theorem center_eq_zpowers_fullTwist {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (fullTwist n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (fullTwist_mem_center n))
  rcases n with _ | m
  · omega
  · have hm2 : 2 ≤ m := by omega
    intro b hb
    have hfix_last : permHom (m + 1) b (Fin.last m) = Fin.last m := by
      by_contra hne
      let k := permHom (m + 1) b (Fin.last m)
      have hk_lt : k.val < m := by
        have hk_ne : k.val ≠ m := fun h ↦ hne (Fin.ext h)
        have := k.isLt
        omega
      by_cases hk0 : k.val = 0
      · let s : Fin ((m + 1) - 1) := ⟨0, by omega⟩
        have hs_move : transposition s k ≠ k := by
          rw [transposition_eq_swap]
          have hkl : k = strand s := Fin.ext (hk0.trans (val_strand s).symm)
          rw [hkl, Equiv.swap_apply_left]
          exact (strand_ne_strandSucc s).symm
        have hs_last : transposition s (Fin.last m) = Fin.last m := by
          rw [transposition_eq_swap]
          exact Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by simp [s]; omega))
            (Fin.ne_of_val_ne (by simp [s]; omega))
        have hcomm : transposition s * permHom (m + 1) b = permHom (m + 1) b * transposition s := by
          rw [← permHom_sigma, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hb (sigma s)]
        have happ := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m)) hcomm
        simp only [Equiv.Perm.mul_apply, hs_last] at happ
        exact hs_move happ
      · let s : Fin ((m + 1) - 1) := ⟨k.val - 1, by omega⟩
        have hs_move : transposition s k ≠ k := by
          rw [transposition_eq_swap]
          have hkr : k = strandSucc s := Fin.ext (by simp [s]; omega)
          rw [hkr, Equiv.swap_apply_right]
          exact strand_ne_strandSucc s
        have hs_last : transposition s (Fin.last m) = Fin.last m := by
          rw [transposition_eq_swap]
          exact Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by simp [s]; omega))
            (Fin.ne_of_val_ne (by simp [s]; omega))
        have hcomm : transposition s * permHom (m + 1) b = permHom (m + 1) b * transposition s := by
          rw [← permHom_sigma, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hb (sigma s)]
        have happ := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m)) hcomm
        simp only [Equiv.Perm.mul_apply, hs_last] at happ
        exact hs_move happ
    obtain ⟨xb, hxb⟩ := (mem_range_mixedBraidHom_iff m b).mpr hfix_last
    obtain ⟨kb, hkb⟩ := mixedBraidHom_eq_zpow_of_comm_pureLastHom hm2 xb fun u ↦ by
      rw [hxb]
      exact (Subgroup.mem_center_iff.mp hb (pureLastHom m u)).symm
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨kb, ?_⟩
    rw [fullTwist_succ_eq_mixedBraidHom m, ← map_zpow,
      zpow_orderedGenProd_inv_fullTwist m kb, ← hkb, hxb]

/-- The Garside full twist viewed as an element of `pureSubgroup n`. -/
def pureFullTwist (n : ℕ) : pureSubgroup n :=
  ⟨fullTwist n, fullTwist_mem_pureSubgroup n⟩

/-- Defining equation for `pureFullTwist`. -/
theorem pureFullTwist_def (n : ℕ) :
    pureFullTwist n = ⟨fullTwist n, fullTwist_mem_pureSubgroup n⟩ :=
  (rfl)

/-- Coercing `pureFullTwist n` to `BraidGroup n` recovers `fullTwist n`. -/
@[simp, grind =]
theorem coe_pureFullTwist (n : ℕ) : (pureFullTwist n : BraidGroup n) = fullTwist n := (rfl)

/-- For every `n : ℕ` (trivial for `n ≤ 1` and infinite cyclic for `n ≥ 2`), the center of
`pureSubgroup n` equals `Subgroup.zpowers (pureFullTwist n)`. -/
theorem center_pureSubgroup_eq_zpowers (n : ℕ) :
    Subgroup.center (pureSubgroup n) = Subgroup.zpowers (pureFullTwist n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rcases n with _ | _ | r
    · intro p _
      have hp : p = 1 := Subtype.ext (eq_one_of_le_one (Nat.zero_le 1) p.val)
      rw [hp]
      exact one_mem _
    · intro p _
      have hp : p = 1 := Subtype.ext (eq_one_of_le_one le_rfl p.val)
      rw [hp]
      exact one_mem _
    · rcases r with _ | m
      · change Subgroup.center (pureSubgroup 2) ≤ Subgroup.zpowers (pureFullTwist 2)
        intro p _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (braidGroup_two_mem_zpowers p.val)
        have hpure : sigma (0 : Fin (2 - 1)) ^ k ∈ pureSubgroup 2 := hk.symm ▸ p.property
        obtain ⟨q, hq⟩ := (sigma_zpow_mem_pureSubgroup_iff (0 : Fin (2 - 1)) k).mp hpure
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨q, Subtype.ext ?_⟩
        simp only [Subgroup.coe_zpow, coe_pureFullTwist, fullTwist_two]
        rw [← hk, hq, ← two_mul, zpow_mul]
        rfl
      · set M := m + 2
        have hM2 : 2 ≤ M := by omega
        intro p hp
        obtain ⟨xp, hxp⟩ := pureSubgroup_le_range_mixedBraidHom M p.property
        obtain ⟨kp, hkp⟩ := mixedBraidHom_eq_zpow_of_comm_pureLastHom hM2 xp fun u ↦ by
          let pu : pureSubgroup (M + 1) := ⟨pureLastHom M u, pureLastHom_mem_pureSubgroup u⟩
          have hcomm_sub := (Subgroup.mem_center_iff.mp hp pu).symm
          rw [hxp]
          exact congrArg Subtype.val hcomm_sub
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨kp, Subtype.ext ?_⟩
        simp only [Subgroup.coe_zpow, coe_pureFullTwist]
        rw [fullTwist_succ_eq_mixedBraidHom M, ← map_zpow,
          zpow_orderedGenProd_inv_fullTwist M kp, ← hkp, hxp]
  · rw [Subgroup.mem_center_iff]
    intro q
    exact Subtype.ext (Subgroup.mem_center_iff.mp (fullTwist_mem_center n) q.val)

/-- For `n ≥ 2`, `pureFullTwist n` has infinite order in `pureSubgroup n`. -/
theorem orderOf_pureFullTwist {n : ℕ} (hn : 2 ≤ n) : orderOf (pureFullTwist n) = 0 := by
  refine orderOf_eq_zero_iff'.mpr fun k hk h ↦ ?_
  have hcoe : fullTwist n ^ k = 1 := by
    simpa only [Subgroup.coe_pow, coe_pureFullTwist, OneMemClass.coe_one] using
      congrArg Subtype.val h
  exact orderOf_eq_zero_iff'.mp (orderOf_fullTwist hn) k hk hcoe

/-- The kernel of `chiHom n` on `FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n` is the cyclic
subgroup generated by `circularZeta n ^ n`. -/
theorem ker_chiHom_eq_zpowers_circularZeta_pow (n : ℕ) :
    (chiHom n).ker = Subgroup.zpowers (circularZeta n ^ n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (chiHom_circularZeta_pow_self n))
  rcases n with _ | m
  · intro x _
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨0, ?_⟩
    ext
    · have hl : ∀ w : FreeGroup (Fin 0), w = 1 := fun w ↦ by
        induction w using FreeGroup.induction_on with
        | one => rfl
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul _ _ hu hv => rw [hu, hv, one_mul]
      exact (hl _).trans (hl _).symm
    · exact eq_one_of_le_one (Nat.zero_le 1) _ |>.trans (eq_one_of_le_one (Nat.zero_le 1) _).symm
  · rcases m with _ | r
    · intro x _
      change x ∈ Subgroup.zpowers (circularZeta 1 ^ 1)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
        (FreeGroup.mem_zpowers_of_subsingleton (0 : Fin 1) x.left)
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨-k, ?_⟩
      rw [pow_one, circularZeta_succ, torusBraid_one]
      have hz_inl : (⟨(FreeGroup.of 0)⁻¹, 1⟩ :
          FreeGroup (Fin 1) ⋊[artinRep 1] BraidGroup 1) =
          SemidirectProduct.inl (FreeGroup.of 0)⁻¹ :=
        rfl
      rw [hz_inl, ← SemidirectProduct.inl.map_zpow]
      ext
      · simp [zpow_neg, hk]
      · exact eq_one_of_le_one le_rfl _ |>.trans (eq_one_of_le_one le_rfl _).symm
    · have hn2 : 2 ≤ r + 2 := by omega
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      have hx_mk : x = ⟨x.left, x.right⟩ := rfl
      rw [hx_mk, chiHom_mk] at hx
      have hx_conj : artinRep (r + 2) x.right = MulAut.conj (x.left)⁻¹ := by
        calc
          artinRep (r + 2) x.right = (MulAut.conj x.left)⁻¹ *
              (MulAut.conj x.left * artinRep (r + 2) x.right) := by simp
          _ = MulAut.conj (x.left)⁻¹ := by rw [hx, mul_one, ← map_inv]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
        ((exists_artinRep_eq_conj_iff_mem_zpowers_fullTwist hn2 x.right).mp
          ⟨(x.left)⁻¹, hx_conj⟩)
      have hconj_eq :
          MulAut.conj (orderedGenProd (r + 2) ^ k) = MulAut.conj (x.left)⁻¹ := by
        rw [← artinRep_fullTwist_zpow, hk, hx_conj]
      have hprod_one : MulAut.conj ((orderedGenProd (r + 2) ^ k)⁻¹ * (x.left)⁻¹) = 1 := by
        rw [map_mul, map_inv, hconj_eq, inv_mul_cancel]
      have hleft_eq : x.left = orderedGenProd (r + 2) ^ (-k) := by
        have hone := eq_one_of_mulAut_conj_eq_one_freeGroup hn2 hprod_one
        have hinv_eq : (x.left)⁻¹ = orderedGenProd (r + 2) ^ k :=
          (inv_mul_eq_one.mp hone).symm
        calc
          x.left = ((x.left)⁻¹)⁻¹ := (inv_inv x.left).symm
          _ = (orderedGenProd (r + 2) ^ k)⁻¹ := by rw [hinv_eq]
          _ = orderedGenProd (r + 2) ^ (-k) :=
            (zpow_neg (orderedGenProd (r + 2)) k).symm
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨k, ?_⟩
      rw [circularZeta_pow_self, zpow_orderedGenProd_inv_fullTwist (r + 2) k]
      exact SemidirectProduct.ext hleft_eq.symm hk

/-- The kernel of `chiHom n` equals the cyclic subgroup generated by
`⟨(orderedGenProd n)⁻¹, fullTwist n⟩`. -/
theorem ker_chiHom_eq_zpowers_orderedGenProd_inv_fullTwist (n : ℕ) :
    (chiHom n).ker = Subgroup.zpowers ⟨(orderedGenProd n)⁻¹, fullTwist n⟩ := by
  rw [ker_chiHom_eq_zpowers_circularZeta_pow, circularZeta_pow_self]

end CentersAndKerChiHom

end TauCeti.BraidGroup
