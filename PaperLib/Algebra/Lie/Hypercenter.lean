module

public import PaperLib.Algebra.Lie.LowDimSolvable
public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.NilpotentExtension

/-!
# Upper Central Series, Hypercenter, Nilpotency Lifting, and Engel Ideal

This file develops the upper central series `LieAlgebra.ucs` and hypercenter
`LieAlgebra.hypercenter` of a Lie algebra, their coincidence with Mathlib's
`LieAlgebra.maxNilpotentIdeal` in Noetherian Lie algebras, nilpotency lifting across
hypercentral ideals, and Towers' Engel ideal `LieAlgebra.engelElementIdeal`, which is characteristic
of `L` over any infinite field.

## Main declarations

* `LieAlgebra.ucs`, `LieAlgebra.hypercenter`: the terms $Z_k(L)$ of the upper central series
  and their union $Z^*(L) = \bigcup_{k \ge 0} Z_k(L)$, together with characteristicity
  (`LieAlgebra.instIsCharacteristicUcs`, `LieAlgebra.instIsCharacteristicHypercenter`),
  transport along `LieEquiv`, and vanishing when `LieAlgebra.center R L = ⊥`.
* `LieAlgebra.hypercenter_eq_maxNilpotentIdeal`: over a Noetherian Lie algebra, $Z^*(L)$
  coincides with `LieAlgebra.maxNilpotentIdeal R L` and is nilpotent (`LieRing.IsNilpotent`).
* `LieAlgebra.isNilpotent_sup_of_le_ucs`, `LieAlgebra.isNilpotent_sup_of_le_hypercenter`,
  `LieAlgebra.isNilpotent_lieSpan_insert_hypercenter`: nilpotency lifting across hypercentral
  ideals, in particular that $\langle x, Z^*(L) \rangle$ is nilpotent for every $x \in L$.
* `LieAlgebra.engelSet`, `LieAlgebra.engelSubalgebra`, `LieAlgebra.engelElementIdeal`: the set and
  nilpotent subalgebra $E(L) = \bigcap_{x \in L} E_L(x)$ of left-Engel elements, which is a
  characteristic Lie ideal contained in `LieAlgebra.hypercenter` over any infinite field and
  finite-dimensional Lie algebra (`LieAlgebra.engelElementIdeal_le_hypercenter`).
* Concrete witnesses on `TauCeti.LieAlgebra.AffineLine`, `LieAlgebra.Engel`, and
  `LieAlgebra.JordanSolvable3Ext`.

## References

* David Towers, Ismael Gutierrez, Luis Fernandez, *The nilpotent graph of a finite0-dimensional
  Lie algebra*, arXiv:2506.19758 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. Upper central series and hypercenter -/

section UpperCentralSeries

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `k`-th term `Z_k(L)` of the upper central series of a Lie algebra `L`. -/
def ucs (k : ℕ) : LieIdeal R L := (⊥ : LieIdeal R L).ucs k

/-- Definitional expansion of `LieAlgebra.ucs`. -/
theorem ucs_def (k : ℕ) : ucs R L k = (⊥ : LieIdeal R L).ucs k := (rfl)

/-- The hypercenter `Z*(L) = ⨆ k, Z_k(L)` of a Lie algebra `L`. -/
def hypercenter : LieIdeal R L := ⨆ k : ℕ, ucs R L k

/-- Definitional expansion of `LieAlgebra.hypercenter`. -/
theorem hypercenter_def : hypercenter R L = ⨆ k : ℕ, ucs R L k := (rfl)

variable {R L}

/-- The zeroth term `Z_0(L)` of the upper central series is `⊥`. -/
@[simp, grind =]
theorem ucs_zero : ucs R L 0 = ⊥ := (rfl)

/-- The `(k + 1)`-th term `Z_{k+1}(L)` of the upper central series is the normalizer of
`Z_k(L)`. -/
@[simp]
theorem ucs_succ (k : ℕ) : ucs R L (k + 1) = (ucs R L k).normalizer :=
  LieSubmodule.ucs_succ (⊥ : LieIdeal R L) k

/-- The first term `Z_1(L)` of the upper central series is the center of `L`. -/
@[grind =]
theorem ucs_one_eq_center : ucs R L 1 = center R L :=
  LieSubmodule.ucs_bot_one

/-- An element `x` lies in `Z_{k+1}(L)` iff `⁅y, x⁆ ∈ Z_k(L)` for all `y : L`. -/
theorem mem_ucs_succ_iff (k : ℕ) {x : L} :
    x ∈ ucs R L (k + 1) ↔ ∀ y : L, ⁅y, x⁆ ∈ ucs R L k := by
  rw [ucs_succ, LieSubmodule.mem_normalizer]

/-- Each term of `LieAlgebra.ucs` is contained in the next. -/
theorem ucs_le_succ (k : ℕ) : ucs R L k ≤ ucs R L (k + 1) := by
  rw [ucs_succ]
  exact LieSubmodule.le_normalizer _

/-- The upper central series `LieAlgebra.ucs R L` is monotone in `k`. -/
theorem ucs_mono : Monotone (ucs R L) :=
  monotone_nat_of_le_succ fun k ↦ ucs_le_succ k

/-- Every term `Z_k(L)` is contained in `LieAlgebra.hypercenter R L`. -/
theorem ucs_le_hypercenter (k : ℕ) : ucs R L k ≤ hypercenter R L :=
  le_iSup (ucs R L) k

/-- The center `center R L` is contained in `LieAlgebra.hypercenter R L`. -/
theorem center_le_hypercenter : center R L ≤ hypercenter R L := by
  rw [← ucs_one_eq_center]
  exact ucs_le_hypercenter 1

/-- Membership in `LieAlgebra.hypercenter R L` means membership in some finite stage
`LieAlgebra.ucs R L k`. -/
@[simp, grind =]
theorem mem_hypercenter_iff {x : L} : x ∈ hypercenter R L ↔ ∃ k : ℕ, x ∈ ucs R L k := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ucs_le_hypercenter k hk⟩
  let S : LieIdeal R L :=
    { carrier := {y : L | ∃ k : ℕ, y ∈ ucs R L k}
      zero_mem' := ⟨0, zero_mem _⟩
      add_mem' := by
        rintro a b ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        exact ⟨max k₁ k₂, add_mem
          (ucs_mono (le_max_left k₁ k₂) hk₁) (ucs_mono (le_max_right k₁ k₂) hk₂)⟩
      smul_mem' := by
        rintro c a ⟨k, hk⟩
        exact ⟨k, Submodule.smul_mem _ c hk⟩
      lie_mem := by
        rintro a b ⟨k, hk⟩
        exact ⟨k, (ucs R L k).lie_mem hk⟩ }
  have hle : hypercenter R L ≤ S := iSup_le fun k y hy ↦ ⟨k, hy⟩
  exact hle hx

/-- Every term `LieAlgebra.ucs R L k` is a characteristic Lie ideal. -/
instance instIsCharacteristicUcs (k : ℕ) : (ucs R L k).IsCharacteristic where
  apply_mem := by
    induction k with
    | zero =>
      intro D x hx
      rw [ucs_zero] at hx ⊢
      exact (LieIdeal.instIsCharacteristicBot).apply_mem D hx
    | succ k ih =>
      intro D x hx
      rw [mem_ucs_succ_iff] at hx ⊢
      intro y
      have hD : D ⁅y, x⁆ = ⁅y, D x⁆ + ⁅D y, x⁆ := by
        rw [D.apply_lie_eq_add, add_comm]
      have hlhs : D ⁅y, x⁆ ∈ ucs R L k := ih D (hx y)
      have hterm : ⁅D y, x⁆ ∈ ucs R L k := hx (D y)
      have hsub : D ⁅y, x⁆ - ⁅D y, x⁆ ∈ ucs R L k := sub_mem hlhs hterm
      rwa [hD, add_sub_cancel_right] at hsub

/-- The hypercenter `LieAlgebra.hypercenter R L` is a characteristic Lie ideal. -/
instance instIsCharacteristicHypercenter : (hypercenter R L).IsCharacteristic where
  apply_mem D {x} hx := by
    rw [mem_hypercenter_iff] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, (ucs R L k).apply_mem_of_isCharacteristic D hk⟩

/-- If `center R L = ⊥`, then every term of `LieAlgebra.ucs R L` is `⊥`. -/
theorem ucs_eq_bot_of_center_eq_bot (hc : center R L = ⊥) (k : ℕ) : ucs R L k = ⊥ := by
  induction k with
  | zero => exact ucs_zero
  | succ k ih =>
    rw [ucs_succ, ih, LieSubmodule.normalizer_bot_eq_maxTrivSubmodule]
    exact hc

/-- If `center R L = ⊥`, then `LieAlgebra.hypercenter R L = ⊥`. -/
theorem hypercenter_eq_bot_of_center_eq_bot (hc : center R L = ⊥) : hypercenter R L = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_hypercenter_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rwa [ucs_eq_bot_of_center_eq_bot hc k] at hk

variable (R L)

/-- A simple Lie algebra has trivial center. -/
theorem center_eq_bot_of_isSimple [IsSimple R L] : center R L = ⊥ := by
  rcases IsSimple.eq_bot_or_eq_top (center R L) with h | h
  · exact h
  · exact False.elim (IsSimple.non_abelian (R := R) (L := L)
      ((isLieAbelian_iff_center_eq_top R L).mpr h))

/-- A semisimple Lie algebra has trivial center. -/
theorem center_eq_bot_of_isSemisimple [IsSemisimple R L] : center R L = ⊥ :=
  eq_bot_iff.mpr ((center_le_radical R L).trans (radical_eq_bot (R := R) (L := L)).le)

end UpperCentralSeries

section Equivalences

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- A Lie algebra equivalence transports `LieAlgebra.ucs R L k` onto `LieAlgebra.ucs R L' k`. -/
@[simp]
theorem ucs_map_equiv (e : L ≃ₗ⁅R⁆ L') (k : ℕ) :
    (ucs R L k).map e.toLieHom = ucs R L' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · intro y' hy'
      obtain ⟨⟨x, hx⟩, hxy⟩ := LieIdeal.mem_map_of_surjective e.surjective hy'
      change e x = y' at hxy
      rw [← hxy]
      rw [mem_ucs_succ_iff] at hx ⊢
      intro z'
      have hpre : ⁅e.symm z', x⁆ ∈ ucs R L k := hx (e.symm z')
      have himg : e ⁅e.symm z', x⁆ ∈ (ucs R L k).map e.toLieHom :=
        LieIdeal.mem_map hpre
      rw [ih, e.map_lie, e.apply_symm_apply] at himg
      exact himg
    · intro y' hy'
      rw [mem_ucs_succ_iff] at hy'
      have hx : e.symm y' ∈ ucs R L (k + 1) := (mem_ucs_succ_iff k).mpr fun x ↦ by
        have himg : e ⁅x, e.symm y'⁆ ∈ ucs R L' k := by
          rw [e.map_lie, e.apply_symm_apply]
          exact hy' (e x)
        rw [← ih] at himg
        obtain ⟨⟨z, hz⟩, hze⟩ := LieIdeal.mem_map_of_surjective e.surjective himg
        change e z = e ⁅x, e.symm y'⁆ at hze
        exact (e.injective hze) ▸ hz
      have himg := LieIdeal.mem_map (f := e.toLieHom) hx
      rwa [LieEquiv.coe_toLieHom, e.apply_symm_apply] at himg

/-- A Lie algebra equivalence transports `LieAlgebra.hypercenter R L` onto
`LieAlgebra.hypercenter R L'`. -/
@[simp]
theorem hypercenter_map_equiv (e : L ≃ₗ⁅R⁆ L') :
    (hypercenter R L).map e.toLieHom = hypercenter R L' := by
  refine le_antisymm ?_ ?_
  · intro y' hy'
    obtain ⟨⟨x, hx⟩, hxy⟩ := LieIdeal.mem_map_of_surjective e.surjective hy'
    change e x = y' at hxy
    rw [← hxy]
    rw [mem_hypercenter_iff] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [← ucs_map_equiv e k]; exact LieIdeal.mem_map hk⟩
  · intro y' hy'
    rw [mem_hypercenter_iff] at hy'
    obtain ⟨k, hk⟩ := hy'
    rw [← ucs_map_equiv e k] at hk
    obtain ⟨⟨x, hx⟩, hxy⟩ := LieIdeal.mem_map_of_surjective e.surjective hk
    change e x = y' at hxy
    rw [← hxy]
    exact LieIdeal.mem_map (ucs_le_hypercenter k hx)

end Equivalences

section NoetherianHypercenter

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [IsNoetherian R L]

/-- In a Noetherian Lie algebra, the upper central series stabilizes at some finite stage. -/
theorem exists_hypercenter_eq_ucs : ∃ k : ℕ, hypercenter R L = ucs R L k := by
  have hc : ∃ k : ℕ, ∀ m : ℕ, k ≤ m → (ucs R L k).toSubmodule = (ucs R L m).toSubmodule :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance
      ⟨fun k ↦ (ucs R L k).toSubmodule, fun _ _ hmn ↦ ucs_mono hmn⟩
  obtain ⟨k, hk⟩ := hc
  refine ⟨k, le_antisymm ?_ (ucs_le_hypercenter k)⟩
  refine iSup_le fun m ↦ ?_
  rcases le_or_gt k m with h | h
  · exact (LieSubmodule.toSubmodule_injective (hk m h)).symm.le
  · exact ucs_mono h.le

/-- In a Noetherian Lie algebra, `LieAlgebra.hypercenter R L` equals
`LieAlgebra.maxNilpotentIdeal R L`. -/
theorem hypercenter_eq_maxNilpotentIdeal :
    hypercenter R L = maxNilpotentIdeal R L := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_hypercenter_eq_ucs (R := R) (L := L)
    rw [hk, ← LieIdeal.isNilpotent_iff_le_maxNilpotentIdeal]
    exact ((ucs R L k).isNilpotent_iff_exists_self_le_ucs).mpr ⟨k, le_rfl⟩
  · have hnil : LieModule.IsNilpotent L (maxNilpotentIdeal R L) :=
      maxNilpotentIdealIsNilpotent R L
    obtain ⟨k, hk⟩ := ((maxNilpotentIdeal R L).isNilpotent_iff_exists_self_le_ucs).mp hnil
    exact hk.trans (ucs_le_hypercenter k)

/-- In a Noetherian Lie algebra, `LieAlgebra.hypercenter R L` is contained in
`TauCeti.LieAlgebra.nilradical R L`. -/
theorem hypercenter_le_nilradical :
    hypercenter R L ≤ TauCeti.LieAlgebra.nilradical R L := by
  rw [hypercenter_eq_maxNilpotentIdeal]
  exact TauCeti.LieAlgebra.maxNilpotentIdeal_le_nilradical R L

/-- In a Noetherian Lie algebra, `LieAlgebra.hypercenter R L` is nilpotent as a Lie algebra. -/
instance isNilpotent_hypercenter : LieRing.IsNilpotent (hypercenter R L) := by
  rw [hypercenter_eq_maxNilpotentIdeal]
  infer_instance

/-- A Noetherian Lie algebra is nilpotent if and only if `LieAlgebra.hypercenter R L = ⊤`. -/
theorem hypercenter_eq_top_iff_isNilpotent :
    hypercenter R L = ⊤ ↔ LieRing.IsNilpotent L := by
  rw [hypercenter_eq_maxNilpotentIdeal]
  refine ⟨fun h ↦ ?_, fun _ ↦ maxNilpotentIdeal_eq_top_of_isNilpotent R L⟩
  have htop : LieRing.IsNilpotent (⊤ : LieIdeal R L) := h ▸ inferInstance
  exact (LieIdeal.topEquiv (R := R) (L := L)).nilpotent_iff_equiv_nilpotent.mp htop

end NoetherianHypercenter

section HypercentralLifting

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma sup_ideal_toSubmodule (S : LieSubalgebra R L) (J : LieIdeal R L) :
    (S ⊔ (J : LieSubalgebra R L)).toSubmodule = S.toSubmodule ⊔ J.toSubmodule := by
  let K' : LieSubalgebra R L :=
    { S.toSubmodule ⊔ J.toSubmodule with
      lie_mem' := by
        intro a b ha hb
        obtain ⟨sa, hsa, ja, hja, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨sb, hsb, jb, hjb, rfl⟩ := Submodule.mem_sup.mp hb
        refine Submodule.mem_sup.mpr ⟨⁅sa, sb⁆, S.lie_mem hsa hsb,
          ⁅sa, jb⁆ + ⁅ja, sb⁆ + ⁅ja, jb⁆, ?_, ?_⟩
        · have h1 : ⁅sa, jb⁆ ∈ J := J.lie_mem hjb
          have h2 : ⁅ja, sb⁆ ∈ J := by
            rw [← lie_skew, neg_mem_iff]
            exact J.lie_mem hja
          exact J.add_mem (J.add_mem h1 h2) (J.lie_mem hjb)
        · simp only [add_lie, lie_add]
          abel }
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · exact (LieSubalgebra.toSubmodule_le_toSubmodule (S ⊔ (J : LieSubalgebra R L)) K').mpr
      (sup_le (fun _ hx ↦ Submodule.mem_sup_left hx) (fun _ hx ↦ Submodule.mem_sup_right hx))
  · exact fun _ hx ↦ (_root_.le_sup_left : S ≤ S ⊔ (J : LieSubalgebra R L)) hx
  · exact fun _ hx ↦
      (_root_.le_sup_right : (J : LieSubalgebra R L) ≤ S ⊔ (J : LieSubalgebra R L)) hx

private theorem comap_incl_le_ucs (K : LieSubalgebra R L) (J : LieIdeal R L) {m : ℕ}
    (hJ : J ≤ ucs R L m) :
    J.comap K.incl ≤ (⊥ : LieIdeal R K).ucs m := by
  have mono_incl : ∀ k : ℕ, ∀ x : K, (x : L) ∈ ucs R L k → x ∈ (⊥ : LieIdeal R K).ucs k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [ucs_zero, LieSubmodule.mem_bot] at hx
      exact (LieSubmodule.mem_bot x).mpr (Subtype.ext hx)
    | succ k ih =>
      intro x hx
      rw [mem_ucs_succ_iff] at hx
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
      intro y
      exact ih ⁅y, x⁆ (hx y.val)
  exact fun x hx ↦ mono_incl m x (hJ (LieIdeal.mem_comap.mp hx))

private theorem isNilpotent_of_isNilpotent_quot_ucs
    (K : LieSubalgebra R L) (J : LieIdeal R L) {m : ℕ} (hJ : J ≤ ucs R L m)
    (hQ : LieRing.IsNilpotent (K ⧸ J.comap K.incl)) :
    LieRing.IsNilpotent K := by
  let J' : LieIdeal R K := J.comap K.incl
  have hle_ucs : J' ≤ (⊥ : LieIdeal R K).ucs m := comap_incl_le_ucs K J hJ
  obtain ⟨c, hc⟩ := (LieModule.isNilpotent_iff R (↥K ⧸ J') (↥K ⧸ J')).mp hQ
  have hKc : LieModule.lowerCentralSeries R (↥K) (↥K ⧸ J') c = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, coe_lowerCentralSeries_ideal_quot_eq (R := R) c, hc]
    rfl
  have h1 : LieModule.lowerCentralSeries R (↥K) (↥K) c ≤ J' := by
    rw [← LieSubmodule.Quotient.map_mk'_eq_bot_le, ← le_bot_iff, ← hKc]
    exact LieModule.map_lowerCentralSeries_le c (LieSubmodule.Quotient.mk' J')
  have h2 : LieModule.lowerCentralSeries R (↥K) (↥K) (c + m) ≤ (⊥ : LieIdeal R K) := by
    change LieSubmodule.lcs (c + m) (⊤ : LieIdeal R K) ≤ ⊥
    rw [LieSubmodule.lcs_add_le_iff c m]
    exact h1.trans hle_ucs
  exact (LieModule.isNilpotent_iff R (↥K) (↥K)).mpr ⟨c + m, le_bot_iff.mp h2⟩

/-- For an ideal `J ≤ ucs R L m`, the image of a subalgebra `S` in `L ⧸ J` is nilpotent if and
only if `S` is nilpotent. -/
theorem isNilpotent_map_mkQ_iff_of_le_ucs (S : LieSubalgebra R L) (J : LieIdeal R L) {m : ℕ}
    (hJ : J ≤ ucs R L m) :
    LieRing.IsNilpotent (S.map J.mkQ) ↔ LieRing.IsNilpotent S := by
  let f : S →ₗ⁅R⁆ (L ⧸ J) := J.mkQ.comp S.incl
  have hrange : f.range = S.map J.mkQ := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hker : f.ker = J.comap S.incl := by
    ext ⟨x, hx⟩
    simp [f, LieIdeal.mem_comap]
  refine ⟨fun hmap ↦ ?_, fun hS ↦ ?_⟩
  · have hQ : LieRing.IsNilpotent (S ⧸ J.comap S.incl) := by
      have iso := f.quotKerEquivRange
      rw [hker, hrange] at iso
      exact (iso.nilpotent_iff_equiv_nilpotent).mpr hmap
    exact isNilpotent_of_isNilpotent_quot_ucs S J hJ hQ
  · have hfr : LieRing.IsNilpotent f.range := LieHom.isNilpotent_range f
    rwa [hrange] at hfr

/-- In a Noetherian Lie algebra, for any ideal `J ≤ hypercenter R L`, `S.map J.mkQ` is nilpotent
if and only if `S` is nilpotent. -/
theorem isNilpotent_map_mkQ_iff_of_le_hypercenter [IsNoetherian R L]
    (S : LieSubalgebra R L) (J : LieIdeal R L) (hJ : J ≤ hypercenter R L) :
    LieRing.IsNilpotent (S.map J.mkQ) ↔ LieRing.IsNilpotent S := by
  obtain ⟨m, hm⟩ := exists_hypercenter_eq_ucs (R := R) (L := L)
  exact isNilpotent_map_mkQ_iff_of_le_ucs S J (hm ▸ hJ)

private lemma map_sup_ideal_mkQ (S : LieSubalgebra R L) (J : LieIdeal R L) :
    (S ⊔ (J : LieSubalgebra R L)).map J.mkQ = S.map J.mkQ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ S.toSubmodule ⊔ J.toSubmodule := by
      rw [← sup_ideal_toSubmodule]
      exact hy
    obtain ⟨s, hs, j, hj, rfl⟩ := Submodule.mem_sup.mp hy'
    refine ⟨s, hs, ?_⟩
    have hj0 : J.mkQ j = 0 := (LieIdeal.mkQ_eq_zero (I := J)).mpr hj
    change J.mkQ s = J.mkQ (s + j)
    rw [map_add, hj0, add_zero]
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, (_root_.le_sup_left : S ≤ S ⊔ (J : LieSubalgebra R L)) hs, rfl⟩

/-- If `J` is an ideal contained in a finite stage `Z_m(L)` of the upper central series, then
`S ⊔ J` is nilpotent if and only if `S` is nilpotent. -/
theorem isNilpotent_sup_ideal_iff_of_le_ucs (S : LieSubalgebra R L) (J : LieIdeal R L) {m : ℕ}
    (hJ : J ≤ ucs R L m) :
    LieRing.IsNilpotent ↥(S ⊔ (J : LieSubalgebra R L)) ↔ LieRing.IsNilpotent S := by
  rw [← isNilpotent_map_mkQ_iff_of_le_ucs (S ⊔ (J : LieSubalgebra R L)) J hJ,
    map_sup_ideal_mkQ S J, isNilpotent_map_mkQ_iff_of_le_ucs S J hJ]

/-- If `S` is a nilpotent subalgebra and `J` is an ideal contained in a finite stage `Z_m(L)` of
the upper central series, then `S ⊔ J` is nilpotent. -/
theorem isNilpotent_sup_of_le_ucs (S : LieSubalgebra R L) (J : LieIdeal R L) {m : ℕ}
    (hJ : J ≤ ucs R L m) [hS : LieRing.IsNilpotent S] :
    LieRing.IsNilpotent ↥(S ⊔ (J : LieSubalgebra R L)) :=
  (isNilpotent_sup_ideal_iff_of_le_ucs S J hJ).mpr hS

/-- In a Noetherian Lie algebra, if `J ≤ hypercenter R L`, then `S ⊔ J` is nilpotent if and only
if `S` is nilpotent. -/
theorem isNilpotent_sup_ideal_iff_of_le_hypercenter [IsNoetherian R L] (S : LieSubalgebra R L)
    (J : LieIdeal R L) (hJ : J ≤ hypercenter R L) :
    LieRing.IsNilpotent ↥(S ⊔ (J : LieSubalgebra R L)) ↔ LieRing.IsNilpotent S := by
  obtain ⟨m, hm⟩ := exists_hypercenter_eq_ucs (R := R) (L := L)
  exact isNilpotent_sup_ideal_iff_of_le_ucs S J (hm ▸ hJ)

/-- In a Noetherian Lie algebra, if `S` is a nilpotent subalgebra and `J ≤ hypercenter R L`, then
`S ⊔ J` is nilpotent. -/
theorem isNilpotent_sup_of_le_hypercenter [IsNoetherian R L] (S : LieSubalgebra R L)
    (J : LieIdeal R L) (hJ : J ≤ hypercenter R L) [hS : LieRing.IsNilpotent S] :
    LieRing.IsNilpotent ↥(S ⊔ (J : LieSubalgebra R L)) :=
  (isNilpotent_sup_ideal_iff_of_le_hypercenter S J hJ).mpr hS

/-- For any element `x` of a Noetherian Lie algebra `L`, the subalgebra `⟨x, Z*(L)⟩` is
nilpotent. -/
theorem isNilpotent_lieSpan_insert_hypercenter [IsNoetherian R L] (x : L) :
    LieRing.IsNilpotent
      (LieSubalgebra.lieSpan R L (insert x (hypercenter R L : Set L))) := by
  let S : LieSubalgebra R L := LieSubalgebra.lieSpan R L {x}
  have hS_span : (S : Submodule R L) = Submodule.span R {x} :=
    LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero
      fun a ha b hb ↦ by rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb, lie_self]
  have hS : LieRing.IsNilpotent S := by
    have hab : IsLieAbelian S := by
      constructor
      intro a b
      have ha : (a : L) ∈ Submodule.span R ({x} : Set L) := hS_span ▸ a.property
      have hb : (b : L) ∈ Submodule.span R ({x} : Set L) := hS_span ▸ b.property
      obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hb
      ext
      change ⁅(a : L), (b : L)⁆ = 0
      rw [← hr₁, ← hr₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    infer_instance
  have hsup : LieRing.IsNilpotent ↥(S ⊔ (hypercenter R L : LieSubalgebra R L)) :=
    isNilpotent_sup_of_le_hypercenter S (hypercenter R L) le_rfl
  have heq : LieSubalgebra.lieSpan R L (insert x (hypercenter R L : Set L)) =
      S ⊔ (hypercenter R L : LieSubalgebra R L) := by
    refine le_antisymm ?_ ?_
    · rw [LieSubalgebra.lieSpan_le]
      rintro y (rfl | hy)
      · exact (_root_.le_sup_left : S ≤ S ⊔ (hypercenter R L : LieSubalgebra R L))
          (LieSubalgebra.subset_lieSpan (Set.mem_singleton y))
      · exact (_root_.le_sup_right :
          (hypercenter R L : LieSubalgebra R L) ≤ S ⊔ (hypercenter R L : LieSubalgebra R L)) hy
    · refine sup_le ?_ ?_
      · rw [LieSubalgebra.lieSpan_le]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact LieSubalgebra.subset_lieSpan (Set.mem_insert y _)
      · exact fun y hy ↦ LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x hy)
  exact heq ▸ hsup

end HypercentralLifting

/-! ### 2. Engel elements and Towers' characteristic Engel ideal -/

section EngelElementIdeal

section General

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The set `E(L) = ⋂ x : L, E_L(x)` of left-Engel elements of `L`: elements `y` such that
for every `x : L`, `(ad R L x ^ n) y = 0` for some `n : ℕ`. -/
def engelSet : Set L := {y : L | ∀ x : L, y ∈ LieSubalgebra.engel R x}

/-- Definitional expansion of `LieAlgebra.engelSet`. -/
theorem engelSet_def : engelSet R L = {y : L | ∀ x : L, y ∈ LieSubalgebra.engel R x} := (rfl)

/-- Membership characterization for `LieAlgebra.engelSet`. -/
@[simp, grind =]
theorem mem_engelSet_iff {y : L} :
    y ∈ engelSet R L ↔ ∀ x : L, ∃ n : ℕ, ((ad R L x) ^ n) y = 0 := by
  simp only [engelSet, Set.mem_ofPred_eq, LieSubalgebra.mem_engel_iff]

/-- The Lie subalgebra `E(L) = ⨅ x : L, LieSubalgebra.engel R x` of left-Engel elements of `L`. -/
def engelSubalgebra : LieSubalgebra R L := ⨅ x : L, LieSubalgebra.engel R x

/-- Definitional expansion of `LieAlgebra.engelSubalgebra`. -/
theorem engelSubalgebra_def : engelSubalgebra R L = ⨅ x : L, LieSubalgebra.engel R x := (rfl)

/-- Membership in `LieAlgebra.engelSubalgebra R L` holds iff `y` lies in
`LieSubalgebra.engel R x` for every `x : L`. -/
@[simp, grind =]
theorem mem_engelSubalgebra_iff {y : L} :
    y ∈ engelSubalgebra R L ↔ ∀ x : L, y ∈ LieSubalgebra.engel R x := by
  rw [← SetLike.mem_coe, engelSubalgebra, iInf, LieSubalgebra.coe_sInf]
  simp only [Set.mem_iInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    SetLike.mem_coe]

/-- As a set, `LieAlgebra.engelSubalgebra R L` coincides with `LieAlgebra.engelSet R L`. -/
@[simp, grind =]
theorem coe_engelSubalgebra :
    (engelSubalgebra R L : Set L) = engelSet R L := by
  ext y
  exact mem_engelSubalgebra_iff R L

/-- In a Noetherian Lie algebra, `LieAlgebra.engelSubalgebra R L` is nilpotent. -/
instance isNilpotent_engelSubalgebra [IsNoetherian R L] :
    LieRing.IsNilpotent (engelSubalgebra R L) :=
  LieSubalgebra.isNilpotent_of_forall_le_engel (engelSubalgebra R L) fun x _ _ hy ↦
    (mem_engelSubalgebra_iff R L).mp hy x

end General

section InfiniteFieldCharacteristic

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private noncomputable def addPowCoeff (A B : Module.End K L) : ℕ → ℕ → Module.End K L
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => A * addPowCoeff A B n 0
  | n + 1, j + 1 => A * addPowCoeff A B n (j + 1) + B * addPowCoeff A B n j

private lemma addPowCoeff_zero (A B : Module.End K L) (n : ℕ) :
    addPowCoeff A B n 0 = A ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addPowCoeff, ih, pow_succ']

private lemma addPowCoeff_one (A B : Module.End K L) (n : ℕ) :
    addPowCoeff A B n 1 = ∑ i ∈ Finset.range n, A ^ i * B * A ^ (n - 1 - i) := by
  induction n with
  | zero => simp [addPowCoeff]
  | succ n ih =>
    rw [addPowCoeff, ih, addPowCoeff_zero, Finset.mul_sum, Finset.sum_range_succ',
      pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n - 1 - i = n - (i + 1) := by omega
    rw [hsub, ← mul_assoc, ← mul_assoc, ← pow_succ']

private lemma addPowCoeff_gt (A B : Module.End K L) :
    ∀ k m : ℕ, k < m → addPowCoeff A B k m = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    cases m with
    | zero => omega
    | succ m => rfl
  | succ k ihk =>
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      rw [addPowCoeff, ihk (m + 1) (by omega), ihk m (by omega), mul_zero, mul_zero, add_zero]

private lemma add_smul_pow_eq_sum (A B : Module.End K L) (n : ℕ) (t : K) :
    (A + t • B) ^ n = ∑ j ∈ Finset.range (n + 1), t ^ j • addPowCoeff A B n j := by
  induction n with
  | zero => simp [addPowCoeff]
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hsplit1 :
        ∑ j ∈ Finset.range (n + 1), A * (t ^ j • addPowCoeff A B n j) =
          ∑ j ∈ Finset.range n, t ^ (j + 1) • (A * addPowCoeff A B n (j + 1)) +
            A * addPowCoeff A B n 0 := by
      simp_rw [mul_smul_comm]
      rw [Finset.sum_range_succ', pow_zero, one_smul]
    have hsplit2 :
        ∑ j ∈ Finset.range (n + 1), (t • B) * (t ^ j • addPowCoeff A B n j) =
          ∑ j ∈ Finset.range (n + 1), t ^ (j + 1) • (B * addPowCoeff A B n j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']
    have htop : addPowCoeff A B n (n + 1) = 0 := addPowCoeff_gt A B n (n + 1) (by omega)
    rw [hsplit1, hsplit2, Finset.sum_range_succ' _ (n + 1), pow_zero, one_smul]
    change _ = ∑ j ∈ Finset.range (n + 1),
        t ^ (j + 1) • (A * addPowCoeff A B n (j + 1) + B * addPowCoeff A B n j) +
      A * addPowCoeff A B n 0
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j ↦ t ^ (j + 1) • (A * addPowCoeff A B n (j + 1))) n,
      htop, mul_zero, smul_zero, add_zero]
    abel

private lemma derivation_ad_pow_eq_add_sum (D : LieDerivation K L L) (x y : L) (n : ℕ) :
    D (((ad K L x) ^ n) y) = ((ad K L x) ^ n) (D y) +
      ∑ i ∈ Finset.range n, ((ad K L x) ^ i) ⁅D x, ((ad K L x) ^ (n - 1 - i)) y⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ad_apply, D.apply_lie_eq_add, ih, lie_add]
    rw [mul_apply_eq_comp, ad_apply]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ' (fun i ↦ ((ad K L x) ^ i) ⁅D x, ((ad K L x) ^ (n - i)) y⁆) n,
      pow_zero, one_apply_eq_self, Nat.sub_zero]
    have hsum : ⁅x, ∑ i ∈ Finset.range n,
        ((ad K L x) ^ i) ⁅D x, ((ad K L x) ^ (n - 1 - i)) y⁆⁆ =
        ∑ i ∈ Finset.range n,
          ((ad K L x) ^ (i + 1)) ⁅D x, ((ad K L x) ^ (n - (i + 1))) y⁆ := by
      have hlin : ∀ z : L, ⁅x, z⁆ = ad K L x z := fun _ ↦ rfl
      simp_rw [hlin, map_sum, ← mul_apply_eq_comp, ← pow_succ']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : n - 1 - i = n - (i + 1) := by omega
      rw [hsub]
    rw [hsum]
    abel

private lemma ad_finrank_pow_eq_zero_of_mem_engel [FiniteDimensional K L]
    {x y : L} (hy : y ∈ LieSubalgebra.engel K x) :
    ((ad K L x) ^ Module.finrank K L) y = 0 := by
  have hmem : y ∈ (ad K L x).maxGenEigenspace 0 :=
    (Module.End.mem_maxGenEigenspace (ad K L x) 0 y).mpr (by
      simpa [zero_smul, sub_zero] using (LieSubalgebra.mem_engel_iff K x y).mp hy)
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat] at hmem
  simpa [zero_smul, sub_zero] using hmem

private lemma apply_mem_engelSubalgebra [Infinite K] [FiniteDimensional K L]
    (D : LieDerivation K L L) {y : L} (hy : y ∈ engelSubalgebra K L) :
    D y ∈ engelSubalgebra K L := by
  rw [mem_engelSubalgebra_iff] at hy ⊢
  intro x
  set n := Module.finrank K L
  rcases eq_or_ne n 0 with hn | hn
  · have : Subsingleton L := Module.finrank_zero_iff.mp hn
    rw [Subsingleton.elim (D y) 0]
    exact (LieSubalgebra.engel K x).zero_mem
  · have hsum_coeff :
        ∑ i ∈ Finset.range n, ((ad K L x) ^ i) ⁅D x, ((ad K L x) ^ (n - 1 - i)) y⁆ = 0 := by
      have hvanish : ∀ t : K,
          ∑ j ∈ Finset.range (n + 1),
            t ^ j • (addPowCoeff (ad K L x) (ad K L (D x)) n j y) = 0 := by
        intro t
        have hy_t := ad_finrank_pow_eq_zero_of_mem_engel (hy (x + t • D x))
        rw [map_add, map_smul, add_smul_pow_eq_sum] at hy_t
        simpa using hy_t
      have hcoeff1 : addPowCoeff (ad K L x) (ad K L (D x)) n 1 y = 0 := by
        refine (Module.forall_dual_apply_eq_zero_iff K
          (addPowCoeff (ad K L x) (ad K L (D x)) n 1 y)).mp fun φ ↦ ?_
        let p : Polynomial K := ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (φ (addPowCoeff (ad K L x) (ad K L (D x)) n j y)) * Polynomial.X ^ j
        have hinf : Set.Infinite {t : K | p.IsRoot t} := by
          have huniv : {t : K | p.IsRoot t} = Set.univ := Set.eq_univ_iff_forall.mpr fun t ↦ by
            rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
            calc Polynomial.eval t p
                = ∑ j ∈ Finset.range (n + 1),
                    Polynomial.eval t
                      (Polynomial.C (φ (addPowCoeff (ad K L x) (ad K L (D x)) n j y)) *
                        Polynomial.X ^ j) := by
                  change (Polynomial.evalRingHom t) p =
                    ∑ j ∈ Finset.range (n + 1), (Polynomial.evalRingHom t)
                      (Polynomial.C (φ (addPowCoeff (ad K L x) (ad K L (D x)) n j y)) *
                        Polynomial.X ^ j)
                  dsimp only [p]
                  exact map_sum (Polynomial.evalRingHom t) _ (Finset.range (n + 1))
              _ = φ (∑ j ∈ Finset.range (n + 1),
                    t ^ j • (addPowCoeff (ad K L x) (ad K L (D x)) n j y)) := by
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                    Polynomial.eval_X, map_smul, smul_eq_mul, mul_comm]
              _ = 0 := by rw [hvanish t, map_zero]
          rw [huniv]
          exact Set.infinite_univ
        have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
        have hpc : p.coeff 1 = 0 := by rw [hp0, Polynomial.coeff_zero]
        have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hpc
        simpa [h1mem] using hpc
      have h1 := congrArg (fun f : Module.End K L ↦ f y)
        (addPowCoeff_one (ad K L x) (ad K L (D x)) n)
      rw [hcoeff1] at h1
      simpa only [LinearMap.sum_apply, mul_apply_eq_comp, ad_apply] using h1.symm
    have hder := derivation_ad_pow_eq_add_sum D x y n
    have hyx : ((ad K L x) ^ n) y = 0 := ad_finrank_pow_eq_zero_of_mem_engel (hy x)
    rw [hyx, map_zero, hsum_coeff, add_zero] at hder
    exact (LieSubalgebra.mem_engel_iff K x (D y)).mpr ⟨n, hder.symm⟩

variable (K L)
variable [Infinite K] [FiniteDimensional K L]

/-- Over an infinite field and finite-dimensional Lie algebra `L`, the Engel subalgebra
`LieAlgebra.engelSubalgebra K L` is a Lie ideal of `L`. -/
def engelElementIdeal : LieIdeal K L :=
  { (engelSubalgebra K L).toSubmodule with
    lie_mem := fun {x y} hy ↦ by
      change ⁅x, y⁆ ∈ engelSubalgebra K L
      have hD := apply_mem_engelSubalgebra (LieDerivation.ad K L x) hy
      have hxy : LieDerivation.ad K L x y = ⁅x, y⁆ := by
        have hcoe := congrArg (fun f : L →ₗ[K] L ↦ f y)
          (LieDerivation.coe_ad_apply_eq_ad_apply (R := K) (L := L) x)
        simpa only [LieDerivation.coeFn_coe, ad_apply] using hcoe
      exact hxy ▸ hD }

variable {K L}

/-- As a Lie subalgebra, `LieAlgebra.engelElementIdeal K L` coincides with
`LieAlgebra.engelSubalgebra K L`. -/
theorem engelElementIdeal_toLieSubalgebra :
    (engelElementIdeal K L).toLieSubalgebra = engelSubalgebra K L :=
  (rfl)

/-- Membership in `LieAlgebra.engelElementIdeal K L` holds iff `y` lies in
`LieSubalgebra.engel K x` for every `x : L`. -/
@[simp, grind =]
theorem mem_engelElementIdeal_iff {y : L} :
    y ∈ engelElementIdeal K L ↔ ∀ x : L, y ∈ LieSubalgebra.engel K x :=
  mem_engelSubalgebra_iff K L

/-- Over an infinite field and finite-dimensional Lie algebra `L`,
`LieAlgebra.engelElementIdeal K L` is a characteristic Lie ideal of `L`. -/
instance instIsCharacteristicEngelElementIdeal : (engelElementIdeal K L).IsCharacteristic where
  apply_mem D {_} hy := apply_mem_engelSubalgebra D hy

variable (K L)

/-- Over an infinite field and finite-dimensional Lie algebra `L`,
`LieAlgebra.engelElementIdeal K L` is contained in `LieAlgebra.hypercenter K L`. -/
theorem engelElementIdeal_le_hypercenter : engelElementIdeal K L ≤ hypercenter K L := by
  rw [hypercenter_eq_maxNilpotentIdeal, ← LieIdeal.isNilpotent_iff_le_maxNilpotentIdeal,
    LieModule.isNilpotent_iff_forall' (R := K)]
  intro x
  refine ⟨Module.finrank K L, ?_⟩
  ext ⟨y, hy⟩
  have hpow : ∀ k : ℕ,
      (((LieModule.toEnd K L (engelElementIdeal K L) x) ^ k) ⟨y, hy⟩ : L) =
        ((ad K L x) ^ k) y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply,
        pow_succ', mul_apply_eq_comp, ad_apply]
      exact congrArg (fun z : L ↦ ⁅x, z⁆) ih
  change
    (((LieModule.toEnd K L (engelElementIdeal K L) x) ^ Module.finrank K L) ⟨y, hy⟩ : L) = 0
  rw [hpow, ad_finrank_pow_eq_zero_of_mem_engel (mem_engelElementIdeal_iff.mp hy x)]

/-- Over an infinite field and finite-dimensional Lie algebra `L`,
`LieAlgebra.engelElementIdeal K L` is contained in `TauCeti.LieAlgebra.nilradical K L`. -/
theorem engelElementIdeal_le_nilradical :
    engelElementIdeal K L ≤ TauCeti.LieAlgebra.nilradical K L :=
  (engelElementIdeal_le_hypercenter K L).trans hypercenter_le_nilradical

end InfiniteFieldCharacteristic

end EngelElementIdeal

end LieAlgebra

/-! ### 3. Concrete structural witnesses -/

section Witnesses

namespace LieAlgebra

namespace AffineLine

open TauCeti.LieAlgebra.AffineLine

/-- Over any field, `LieAlgebra.hypercenter K (TauCeti.LieAlgebra.AffineLine K) = ⊥`. -/
theorem hypercenter_eq_bot (K : Type*) [Field K] :
    LieAlgebra.hypercenter K (TauCeti.LieAlgebra.AffineLine K) = ⊥ := by
  rw [LieAlgebra.hypercenter_eq_maxNilpotentIdeal, maxNilpotentIdeal_eq_bot]

/-- Over any commutative ring,
`LieAlgebra.engelSubalgebra K (TauCeti.LieAlgebra.AffineLine K) = ⊥`. -/
theorem engelSubalgebra_eq_bot (K : Type*) [CommRing K] :
    LieAlgebra.engelSubalgebra K (TauCeti.LieAlgebra.AffineLine K) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [LieAlgebra.mem_engelSubalgebra_iff] at hu
  obtain ⟨n₁, hn₁⟩ := (LieSubalgebra.mem_engel_iff K (dilation K) u).mp (hu (dilation K))
  have hd : ⁅dilation K, u⁆ = 0 := by
    have hpow := congrArg (fun f : Module.End K (TauCeti.LieAlgebra.AffineLine K) ↦ f u)
      (ad_pow (dilation K) (Nat.succ_ne_zero n₁))
    have hzero :
        (LieAlgebra.ad K (TauCeti.LieAlgebra.AffineLine K) (dilation K) ^ (n₁ + 1)) u = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hn₁, map_zero]
    rw [hzero, Nat.succ_sub_one, fst_dilation, one_pow, one_smul, LieAlgebra.ad_apply] at hpow
    exact hpow.symm
  have hu2 : u.2 = 0 := by simpa using congrArg Prod.snd hd
  let w : TauCeti.LieAlgebra.AffineLine K := dilation K + translation K
  have hw1 : w.1 = 1 := by simp [w]
  obtain ⟨n₂, hn₂⟩ := (LieSubalgebra.mem_engel_iff K w u).mp (hu w)
  have hw : ⁅w, u⁆ = 0 := by
    have hpow := congrArg (fun f : Module.End K (TauCeti.LieAlgebra.AffineLine K) ↦ f u)
      (ad_pow w (Nat.succ_ne_zero n₂))
    have hzero : (LieAlgebra.ad K (TauCeti.LieAlgebra.AffineLine K) w ^ (n₂ + 1)) u = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hn₂, map_zero]
    rw [hzero, Nat.succ_sub_one, hw1, one_pow, one_smul, LieAlgebra.ad_apply] at hpow
    exact hpow.symm
  have hu1 : u.1 = 0 := by
    simpa [w, hu2] using congrArg Prod.snd hw
  ext <;> assumption

end AffineLine

namespace Engel

/-- For the 4-dimensional Engel filiform algebra `LieAlgebra.Engel K` over any field,
`LieAlgebra.hypercenter K (Engel K) = ⊤`. -/
theorem hypercenter_eq_top (K : Type*) [Field K] :
    LieAlgebra.hypercenter K (Engel K) = ⊤ :=
  (LieAlgebra.hypercenter_eq_top_iff_isNilpotent).mpr inferInstance

end Engel

namespace JordanSolvable3Ext

/-- Over any commutative ring, every positive term of the upper central series of
`LieAlgebra.JordanSolvable3Ext R` equals its center, so `hypercenter = center`. -/
theorem hypercenter_eq_center (R : Type*) [CommRing R] :
    LieAlgebra.hypercenter R (JordanSolvable3Ext R) =
      LieAlgebra.center R (JordanSolvable3Ext R) := by
  have hucs : ∀ k : ℕ, LieAlgebra.ucs R (JordanSolvable3Ext R) (k + 1) =
      LieAlgebra.center R (JordanSolvable3Ext R) := by
    intro k
    induction k with
    | zero => exact LieAlgebra.ucs_one_eq_center
    | succ k ih =>
      refine le_antisymm ?_ ?_
      · intro x hx
        rw [LieAlgebra.mem_ucs_succ_iff] at hx
        have h3 := hx (e3 R)
        have h1 := hx (e1 R)
        rw [ih, mem_center_iff] at h3 h1
        rw [mem_center_iff]
        have hc2 : x.c2 = 0 := by simpa [e3_def] using h3.2.1
        have hc1 : x.c1 = 0 := by simpa [e3_def, hc2] using h3.1
        have hc3 : x.c3 = 0 := by simpa [e1_def] using h1.1
        exact ⟨hc1, hc2, hc3⟩
      · rw [← ih]
        exact LieAlgebra.ucs_le_succ (k + 1)
  refine le_antisymm (iSup_le fun k ↦ ?_) LieAlgebra.center_le_hypercenter
  cases k with
  | zero => rw [LieAlgebra.ucs_zero]; exact bot_le
  | succ k => rw [hucs k]

/-- Over any nontrivial commutative ring, `⊥ < LieAlgebra.hypercenter R (JordanSolvable3Ext R)`. -/
theorem bot_lt_hypercenter (R : Type*) [CommRing R] [Nontrivial R] :
    ⊥ < LieAlgebra.hypercenter R (JordanSolvable3Ext R) := by
  rw [hypercenter_eq_center, bot_lt_iff_ne_bot]
  intro hbot
  have he4 : e4 R ∈ LieAlgebra.center R (JordanSolvable3Ext R) :=
    (mem_center_iff (e4 R)).mpr ⟨rfl, rfl, rfl⟩
  rw [hbot, LieSubmodule.mem_bot] at he4
  exact one_ne_zero (congrArg c4 he4)

/-- Over any nontrivial commutative ring, `LieAlgebra.hypercenter R (JordanSolvable3Ext R) < ⊤`. -/
theorem hypercenter_lt_top (R : Type*) [CommRing R] [Nontrivial R] :
    LieAlgebra.hypercenter R (JordanSolvable3Ext R) < ⊤ := by
  rw [hypercenter_eq_center, lt_top_iff_ne_top]
  intro htop
  have he1 : e1 R ∈ LieAlgebra.center R (JordanSolvable3Ext R) := htop ▸ LieSubmodule.mem_top _
  rw [mem_center_iff] at he1
  exact one_ne_zero he1.1

end JordanSolvable3Ext

end LieAlgebra

end Witnesses
