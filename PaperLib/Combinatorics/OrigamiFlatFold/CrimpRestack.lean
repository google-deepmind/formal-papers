module

public import PaperLib.Combinatorics.Rigidity.OrigamiFlatFold.CrimpRestackKey

/-!
# Flat-Foldable Single-Vertex Origami: 3-Bucket Restacking and Exact Crimp Equivalence

Backward 3-bucket lexicographic restacking proving that every flat-foldable single-vertex layering
crimps cleanly at any weak local minimum sector with opposite bounding crease signs, yielding the
exact equivalences `isFoldableFlatVertex_iff_crimpAtOne` and `isFoldableFlatVertex_iff_crimp`.

## Main declarations

- `isFoldableFlatVertex_to_crimpAtOne`, `isFoldableFlatVertex_iff_crimpAtOne`,
  `isFoldableFlatVertex_iff_crimp`.
-/

@[expose] public section

namespace OrigamiFlatFold

section CrimpRestack
open PaperLib.OrigamiFlatFold
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma restack_no_piercing_w0 {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {c x y : Fin (2 * (n - 1))}
    (hxy_pair : (x = cyclicPred (by omega) c ∧ y = c) ∨ (x = c ∧ y = cyclicPred (by omega) c))
    (hbet : restackKey hn2 α σ x < restackKey hn2 α σ ⟨0, by omega⟩ ∧
      restackKey hn2 α σ ⟨0, by omega⟩ < restackKey hn2 α σ y)
    (hp : foldedCreasePos α ⟨0, by omega⟩ < foldedCreasePos α (crimpKeepIdx hn2 c) ∧
      foldedCreasePos α (crimpKeepIdx hn2 c) < foldedCreasePos α ⟨3, by omega⟩)
    (hσ_xy : σ (restackSecOf hn2 c x) < σ (restackSecOf hn2 c y))
    (hbet_σ : ∀ s : Fin (2 * n), σ (restackSecOf hn2 c x) < σ s →
      σ s < σ (restackSecOf hn2 c y) →
      min (σ (cyclicPred (by omega) (crimpKeepIdx hn2 c))) (σ (crimpKeepIdx hn2 c)) < σ s ∧
        σ s < max (σ (cyclicPred (by omega) (crimpKeepIdx hn2 c))) (σ (crimpKeepIdx hn2 c))) :
    False := by
  let h2n : 0 < 2 * n := by omega
  let h2n' : 0 < 2 * (n - 1) := by omega
  let i0 : Fin (2 * n) := ⟨0, h2n⟩; let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩; let i3 : Fin (2 * n) := ⟨3, by omega⟩
  let u0 : Fin (2 * (n - 1)) := ⟨0, h2n'⟩; let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  have hkey_lt := restackKey_lt_iff hn2 α σ
  have hb_ne_one := fun {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) ↦ restackBucket_ne_one hn2 α σ hu
  set p := foldedCreasePos α; set b := restackBucket hn2 α σ
  obtain ⟨_, hp02, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp01 : p i0 < p i1 := lt_of_le_of_lt hp02 hp21
  have hp23 : p i2 < p i3 := lt_of_lt_of_le hp21 hp13
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 : σ i0 < σ i2 := lt_trans hσ01 hσ12
  have hsucc0 : cyclicSucc h2n i0 = i1 := by
    ext; simp [i0, i1, Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
  have hsucc2 : cyclicSucc h2n i2 = i3 := by
    ext; simp [i2, i3, cyclicSucc_val, Nat.mod_eq_of_lt (show 3 < 2 * n by omega)]
  have hkeep0 : crimpKeepIdx hn2 u0 = i0 := rfl
  have hkeep1 : crimpKeepIdx hn2 u1 = i3 := by ext; simp [u1, i3]
  have hb_u0 : b u0 = 1 := restackBucket_zero hn2 α σ
  have hc0 : c ≠ u0 := fun h ↦ by rw [h, hkeep0] at hp; exact lt_irrefl _ hp.1
  have hc1 : c ≠ u1 := fun h ↦ by rw [h, hkeep1] at hp; exact lt_irrefl _ hp.2
  have hx_mem : x = cyclicPred h2n' c ∨ x = c := hxy_pair.imp And.left And.left
  have hy_mem : y = cyclicPred h2n' c ∨ y = c := hxy_pair.symm.imp And.right And.right
  have hyx_pair := hxy_pair.symm.imp And.symm And.symm
  have hx0 := restack_ne_zero_of_pair hn2 hc0 hc1 hx_mem
  have hy0 := restack_ne_zero_of_pair hn2 hc0 hc1 hy_mem
  have hbx : b x = 0 := (hb_ne_one hx0).resolve_right fun h2 ↦ by
    have := hbet.1; rw [hkey_lt, h2, hb_u0] at this; simp at this
  have hby : b y = 2 := (hb_ne_one hy0).resolve_left fun h0 ↦ by
    have := hbet.2; rw [hkey_lt, hb_u0, h0] at this; simp at this
  have hc1' : c.val ≠ 1 := fun h ↦ hc1 (Fin.ext h)
  rw [restackSecOf_of_ne_one hn2 hc1' x, restackSecOf_of_ne_one hn2 hc1' y] at hσ_xy hbet_σ
  set kc := crimpKeepIdx hn2 c; set kx := crimpKeepIdx hn2 x; set ky := crimpKeepIdx hn2 y
  obtain ⟨hmin_x, _, _, hsod_x⟩ := restack_endpoint_props hn2 hpos hK c x hx_mem hx0
  obtain ⟨_, hmax_y, hsev_y, _⟩ := restack_endpoint_props hn2 hpos hK c y hy_mem hy0
  have hnp0 : σ kx < σ i0 → σ i0 < σ ky → ¬ p kc < p i1 := fun h1 h2 hlt ↦
    hσ.no_piercing (i := kc) (j := i0)
      (by rw [hsucc0, min_eq_left (le_of_lt hp01), max_eq_right (le_of_lt hp01)]
          exact ⟨hp.1, hlt⟩) (hbet_σ i0 h1 h2)
  have hnp2 : σ kx < σ i2 → σ i2 < σ ky → ¬ p i2 < p kc := fun h1 h2 hgt ↦
    hσ.no_piercing (i := kc) (j := i2)
      (by rw [hsucc2, min_eq_left (le_of_lt hp23), max_eq_right (le_of_lt hp23)]
          exact ⟨hgt, hp.2⟩) (hbet_σ i2 h1 h2)
  rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hx0 hbx with
      hx0' | ⟨hx0', hx1', hxm⟩ | ⟨hx1', hx2', hxm⟩ <;>
    rcases restackBucket_eq_two_elim hn2 hy0 hby with
      hy2' | ⟨hy0', hy1', hym⟩ | ⟨hy1', hy2', hym⟩
  · exact not_lt.mpr (le_trans (not_lt.mp (hnp0 hx0' (lt_trans hσ02 hy2')))
      (not_lt.mp (hnp2 (lt_trans hx0' hσ02) hy2'))) hp21
  · have ⟨hgt0', _, _⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ hc0 hc1 hyx_pair
      (lt_of_lt_of_le hp21 (not_lt.mp (hnp0 hx0' hy0'))) hy0' hy1' hym
    exact lt_irrefl _ (lt_trans hx0' hgt0')
  · exact hnp0 hx0' (lt_trans hσ01 hy1') (lt_of_le_of_lt (le_trans hmax_y hym) hp21)
  · exact hnp2 (lt_trans hx1' hσ12) hy2' (lt_of_lt_of_le hp21 (le_trans hxm hmin_x))
  · rcases Nat.even_or_odd (kc : ℕ) with he | ho
    · exact not_lt.mpr (le_trans hym (le_trans hxm hmin_x)) (hsev_y he)
    · exact not_lt.mpr (le_trans hmax_y (le_trans hym hxm)) (hsod_x ho)
  · exact not_lt.mpr (le_trans hxm (le_trans hmin_x (le_trans hmax_y hym))) hp21
  · have ⟨_, hlt2', _⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ hc0 hc1 hxy_pair
      (lt_of_le_of_lt (not_lt.mp (hnp2 hx2' hy2')) hp21) hx1' hx2' hxm
    exact lt_irrefl _ (lt_trans hy2' hlt2')
  · exact lt_irrefl _ (lt_trans (lt_trans hy1' hx1') hσ_xy)
  · rcases Nat.even_or_odd (kc : ℕ) with he | ho
    · exact not_lt.mpr (le_trans hym (le_trans hxm hmin_x)) (hsev_y he)
    · exact not_lt.mpr (le_trans hmax_y (le_trans hym hxm)) (hsod_x ho)

private lemma restack_no_piercing_c01 {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {c w x y : Fin (2 * (n - 1))}
    (hw0 : w.val ≠ 0) (hc01 : c = ⟨0, by omega⟩ ∨ c = ⟨1, by omega⟩)
    (hxy_pair : (x = cyclicPred (by omega) c ∧ y = c) ∨ (x = c ∧ y = cyclicPred (by omega) c))
    (hbet : restackKey hn2 α σ x < restackKey hn2 α σ w ∧
      restackKey hn2 α σ w < restackKey hn2 α σ y)
    (hp : min (foldedCreasePos α (crimpKeepIdx hn2 w))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 w))) <
        foldedCreasePos α (crimpKeepIdx hn2 c) ∧
      foldedCreasePos α (crimpKeepIdx hn2 c) <
        max (foldedCreasePos α (crimpKeepIdx hn2 w))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 w))))
    (hkill_σ : σ (restackSecOf hn2 c x) < σ (crimpKeepIdx hn2 w) →
      σ (crimpKeepIdx hn2 w) < σ (restackSecOf hn2 c y) → False) : False := by
  let h2n' : 0 < 2 * (n - 1) := by omega
  let i0 : Fin (2 * n) := ⟨0, by omega⟩; let i2 : Fin (2 * n) := ⟨2, by omega⟩
  let u0 : Fin (2 * (n - 1)) := ⟨0, h2n'⟩; let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  let ulast : Fin (2 * (n - 1)) := ⟨2 * (n - 1) - 1, by omega⟩
  have hkey_lt := restackKey_lt_iff hn2 α σ
  have hb_ne_one := fun {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) ↦ restackBucket_ne_one hn2 α σ hu
  set b := restackBucket hn2 α σ; set kw := crimpKeepIdx hn2 w
  obtain ⟨_, hp02, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp01 := lt_of_le_of_lt hp02 hp21; have hp23 := lt_of_lt_of_le hp21 hp13
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 := lt_trans hσ01 hσ12
  have hpred1' : cyclicPred h2n' u1 = u0 := by
    ext; simp [u1, u0, cyclicPred_val, show 1 + 2 * (n - 1) - 1 = 2 * (n - 1) by omega]
  have hpred0' : cyclicPred h2n' u0 = ulast := by ext; simp [u0, ulast]
  have hkeep0 : crimpKeepIdx hn2 u0 = i0 := rfl
  have hkeep1 : crimpKeepIdx hn2 u1 = ⟨3, by omega⟩ := by ext; simp [u1]
  have hb_u0 : b u0 = 1 := restackBucket_zero hn2 α σ; have hkxy := lt_trans hbet.1 hbet.2
  rcases hc01 with rfl | rfl
  · have hbw0_iff : b w = 0 ↔ σ kw < σ i0 := by
      rcases hb_ne_one hw0 with h0 | h2
      · simp only [h0, true_iff]
        rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hw0 h0 with
            hlt | ⟨_, _, hge1⟩ | ⟨_, _, hge2⟩
        · exact hlt
        · exact absurd (lt_of_le_of_lt (le_trans hp01.le hge1) hp.1) (lt_irrefl _)
        · exact absurd (lt_of_le_of_lt (le_trans hp02 hge2) hp.1) (lt_irrefl _)
      · simp only [h2, show (2 : Fin 3) ≠ 0 by decide, false_iff, not_lt]
        rcases restackBucket_eq_two_elim hn2 hw0 h2 with hgt2 | ⟨hgt0, _, _⟩ | ⟨hgt1, _, _⟩
        · exact le_of_lt (lt_trans hσ02 hgt2)
        · exact le_of_lt hgt0
        · exact le_of_lt (lt_trans hσ01 hgt1)
    rw [hpred0'] at hxy_pair
    rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hbl : b ulast = 0 := (hb_ne_one (u := ulast) (by dsimp [ulast]; omega)).resolve_right
        fun h2 ↦ by rw [hkey_lt, h2, hb_u0] at hkxy; simp at hkxy
      have hbw : b w = 0 := (hb_ne_one hw0).resolve_right fun h2 ↦ by
        have := hbet.2; rw [hkey_lt, h2, hb_u0] at this; simp at this
      have h1 := hbet.1; rw [hkey_lt, hbl, hbw] at h1
      exact hkill_σ (by rw [restackSecOf_of_ne_one hn2 (by simp)]; simpa using h1)
        (by rw [restackSecOf_self, hkeep0]; exact hbw0_iff.mp hbw)
    · have hbl : b ulast = 2 := (hb_ne_one (u := ulast) (by dsimp [ulast]; omega)).resolve_left
        fun h0 ↦ by rw [hkey_lt, hb_u0, h0] at hkxy; simp at hkxy
      have hbw : b w = 2 := (hb_ne_one hw0).resolve_left fun h0 ↦ by
        have := hbet.1; rw [hkey_lt, hb_u0, h0] at this; simp at this
      have h2 := hbet.2; rw [hkey_lt, hbw, hbl] at h2
      have hgt0 : σ i0 < σ kw := lt_of_le_of_ne
        (not_lt.mp fun h ↦ absurd (hbw0_iff.mpr h) (by rw [hbw]; decide))
        (restack_kept_ne_012 hn2 σ hw0).1.symm
      exact hkill_σ (by rw [restackSecOf_self, hkeep0]; exact hgt0)
        (by rw [restackSecOf_of_ne_one hn2 (by simp)]; simpa using h2)
  · have hbw2_iff : b w = 2 ↔ σ i2 < σ kw := by
      rcases hb_ne_one hw0 with h0 | h2
      · simp only [h0, show (0 : Fin 3) ≠ 2 by decide, false_iff, not_lt]
        rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hw0 h0 with
            hlt0 | ⟨_, hlt1, _⟩ | ⟨_, hlt2, _⟩
        · exact le_of_lt (lt_trans hlt0 hσ02)
        · exact le_of_lt (lt_trans hlt1 hσ12)
        · exact le_of_lt hlt2
      · simp only [h2, true_iff]
        rcases restackBucket_eq_two_elim hn2 hw0 h2 with hgt2 | ⟨_, _, hle1⟩ | ⟨_, _, hle2⟩
        · exact hgt2
        · exact absurd (lt_of_lt_of_le (hkeep1 ▸ hp.2) (le_trans hle1 hp13)) (lt_irrefl _)
        · exact absurd (lt_of_lt_of_le (hkeep1 ▸ hp.2) (le_trans hle2 hp23.le)) (lt_irrefl _)
    rw [hpred1'] at hxy_pair
    rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hbu : b u1 = 2 := (hb_ne_one (u := u1) Nat.one_ne_zero).resolve_left fun h0 ↦ by
        rw [hkey_lt, hb_u0, h0] at hkxy; simp at hkxy
      have hbw : b w = 2 := (hb_ne_one hw0).resolve_left fun h0 ↦ by
        have := hbet.1; rw [hkey_lt, hb_u0, h0] at this; simp at this
      have h2 := hbet.2; rw [hkey_lt, hbw, hbu] at h2
      exact hkill_σ (by rw [restackSecOf_one_zero]; exact hbw2_iff.mp hbw)
        (by rw [restackSecOf_self]; simpa using h2)
    · have hbu : b u1 = 0 := (hb_ne_one (u := u1) Nat.one_ne_zero).resolve_right fun h2 ↦ by
        rw [hkey_lt, h2, hb_u0] at hkxy; simp at hkxy
      have hbw : b w = 0 := (hb_ne_one hw0).resolve_right fun h2 ↦ by
        have := hbet.2; rw [hkey_lt, h2, hb_u0] at this; simp at this
      have h1 := hbet.1; rw [hkey_lt, hbu, hbw] at h1
      have hlt2 : σ kw < σ i2 := lt_of_le_of_ne
        (not_lt.mp fun h ↦ absurd (hbw2_iff.mpr h) (by rw [hbw]; decide))
        (restack_kept_ne_012 hn2 σ hw0).2.2
      exact hkill_σ (by rw [restackSecOf_self]; simpa using h1)
        (by rw [restackSecOf_one_zero]; exact hlt2)

private lemma restack_no_piercing_general {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {c w x y : Fin (2 * (n - 1))}
    (hw0 : w.val ≠ 0) (hc0 : c ≠ ⟨0, by omega⟩) (hc1 : c ≠ ⟨1, by omega⟩)
    (hxy_pair : (x = cyclicPred (by omega) c ∧ y = c) ∨ (x = c ∧ y = cyclicPred (by omega) c))
    (hbet : restackKey hn2 α σ x < restackKey hn2 α σ w ∧
      restackKey hn2 α σ w < restackKey hn2 α σ y)
    (hp : min (foldedCreasePos α (crimpKeepIdx hn2 w))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 w))) <
        foldedCreasePos α (crimpKeepIdx hn2 c) ∧
      foldedCreasePos α (crimpKeepIdx hn2 c) <
        max (foldedCreasePos α (crimpKeepIdx hn2 w))
        (foldedCreasePos α (cyclicSucc (by omega) (crimpKeepIdx hn2 w))))
    (hkill_σ : σ (restackSecOf hn2 c x) < σ (crimpKeepIdx hn2 w) →
      σ (crimpKeepIdx hn2 w) < σ (restackSecOf hn2 c y) → False) : False := by
  let h2n : 0 < 2 * n := by omega
  let h2n' : 0 < 2 * (n - 1) := by omega
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 : σ ⟨0, by omega⟩ < σ ⟨2, by omega⟩ := lt_trans hσ01 hσ12
  have hb_ne_one := fun {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) ↦ restackBucket_ne_one hn2 α σ hu
  have hkey_lt := restackKey_lt_iff hn2 α σ
  have hkxy := lt_trans hbet.1 hbet.2
  have hx_mem : x = cyclicPred h2n' c ∨ x = c := hxy_pair.imp And.left And.left
  have hy_mem : y = cyclicPred h2n' c ∨ y = c := hxy_pair.symm.imp And.right And.right
  have hyx_pair := hxy_pair.symm.imp And.symm And.symm
  have hx0 := restack_ne_zero_of_pair hn2 hc0 hc1 hx_mem
  have hy0 := restack_ne_zero_of_pair hn2 hc0 hc1 hy_mem
  have hc1' : c.val ≠ 1 := fun h ↦ hc1 (Fin.ext h)
  rw [restackSecOf_of_ne_one hn2 hc1' x, restackSecOf_of_ne_one hn2 hc1' y] at hkill_σ
  set kw := crimpKeepIdx hn2 w
  set kc := crimpKeepIdx hn2 c
  set kx := crimpKeepIdx hn2 x
  set ky := crimpKeepIdx hn2 y
  obtain ⟨hmin_x, _, _, _⟩ := restack_endpoint_props hn2 hpos hK c x hx_mem hx0
  obtain ⟨_, hmax_y, _, _⟩ := restack_endpoint_props hn2 hpos hK c y hy_mem hy0
  have hnot_adj : ∀ z : Fin (2 * (n - 1)), (z = cyclicPred h2n' c ∨ z = c) → z.val ≠ 0 →
      σ kw ≠ σ (crimpKeepIdx hn2 z) := fun z hz hz0 heq ↦ by
    have hkweq : kw = crimpKeepIdx hn2 z := σ.injective heq
    rw [hkweq] at hp
    rcases hz with rfl | rfl
    · have hsucc_z : cyclicSucc h2n (crimpKeepIdx hn2 (cyclicPred h2n' c)) = kc := by
        have := crimpKeepIdx_cyclicSucc hn2 (cyclicPred h2n' c)
        simp only [hz0, ↓reduceIte, cyclicSucc_cyclicPred] at this; exact this.symm
      rw [hsucc_z] at hp
      exact lt_asymm ((min_lt_iff.mp hp.1).resolve_right (lt_irrefl _))
        ((lt_max_iff.mp hp.2).resolve_right (lt_irrefl _))
    · exact lt_asymm ((min_lt_iff.mp hp.1).resolve_left (lt_irrefl _))
        ((lt_max_iff.mp hp.2).resolve_left (lt_irrefl _))
  have hwy_ne : σ kw ≠ σ ky := hnot_adj y hy_mem hy0
  have hwx_ne : σ kw ≠ σ kx := hnot_adj x hx_mem hx0
  rcases hb_ne_one hx0 with hbx | hbx <;> rcases hb_ne_one hy0 with hby | hby
  · rcases hb_ne_one hw0 with hbw | hbw
    · have h1 := hbet.1; have h2 := hbet.2
      rw [hkey_lt, hbx, hbw] at h1; rw [hkey_lt, hbw, hby] at h2
      exact hkill_σ (by simpa using h1) (by simpa using h2)
    · have h2 := hbet.2; rw [hkey_lt, hbw, hby] at h2; simp at h2
  · rcases hb_ne_one hw0 with hbw | hbw
    · have h1 := hbet.1; rw [hkey_lt, hbx, hbw] at h1
      have hlt_xw : σ kx < σ kw := by simpa using h1
      rcases lt_or_gt_of_ne hwy_ne with hlt_wy | hlt_yw
      · exact hkill_σ hlt_xw hlt_wy
      · rcases restackBucket_eq_two_elim hn2 hy0 hby with
            hy2' | ⟨hy0', hy1', hym⟩ | ⟨hy1', _, hym⟩
        · rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hw0 hbw with
              hw0' | ⟨_, hw1', _⟩ | ⟨_, hw2', _⟩
          · exact lt_irrefl _ (lt_trans (lt_trans hσ02 (lt_trans hy2' hlt_yw)) hw0')
          · exact lt_irrefl _ (lt_trans (lt_trans hσ12 (lt_trans hy2' hlt_yw)) hw1')
          · exact lt_irrefl _ (lt_trans (lt_trans hy2' hlt_yw) hw2')
        · rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hw0 hbw with
              hw0' | ⟨_, _, hwm⟩ | ⟨_, _, hwm⟩
          · exact lt_irrefl _ (lt_trans (lt_trans hy0' hlt_yw) hw0')
          · exact lt_irrefl _ (lt_of_le_of_lt (le_trans hmax_y (le_trans hym hwm)) hp.1)
          · have ⟨_, _, hbx2⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ hc0 hc1
              hyx_pair (lt_of_le_of_lt hwm hp.1) hy0' hy1' hym
            exact absurd (hbx.symm.trans hbx2) (by decide)
        · rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hw0 hbw with
              hw0' | ⟨_, hw1', _⟩ | ⟨_, _, hwm⟩
          · exact lt_irrefl _ (lt_trans (lt_trans hσ01 (lt_trans hy1' hlt_yw)) hw0')
          · exact lt_irrefl _ (lt_trans (lt_trans hy1' hlt_yw) hw1')
          · exact lt_irrefl _ (lt_of_le_of_lt (le_trans hmax_y (le_trans hym hwm)) hp.1)
    · have h2 := hbet.2; rw [hkey_lt, hbw, hby] at h2
      have hlt_wy : σ kw < σ ky := by simpa using h2
      rcases lt_or_gt_of_ne hwx_ne with hlt_wx | hlt_xw
      · rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hx0 hbx with
            hx0' | ⟨_, hx1', hxm⟩ | ⟨hx1', hx2', hxm⟩
        · rcases restackBucket_eq_two_elim hn2 hw0 hbw with
              hw2' | ⟨hw0', _, _⟩ | ⟨hw1', _, _⟩
          · exact lt_irrefl _ (lt_trans (lt_trans hσ02 hw2') (lt_trans hlt_wx hx0'))
          · exact lt_irrefl _ (lt_trans hw0' (lt_trans hlt_wx hx0'))
          · exact lt_irrefl _ (lt_trans (lt_trans hσ01 hw1') (lt_trans hlt_wx hx0'))
        · rcases restackBucket_eq_two_elim hn2 hw0 hbw with
              hw2' | ⟨_, _, hwm⟩ | ⟨hw1', _, _⟩
          · exact lt_irrefl _ (lt_trans (lt_trans hσ12 hw2') (lt_trans hlt_wx hx1'))
          · exact lt_irrefl _ (lt_of_lt_of_le hp.2 (le_trans hwm (le_trans hxm hmin_x)))
          · exact lt_irrefl _ (lt_trans hw1' (lt_trans hlt_wx hx1'))
        · rcases restackBucket_eq_two_elim hn2 hw0 hbw with
              hw2' | ⟨_, _, hwm⟩ | ⟨_, _, hwm⟩
          · exact lt_irrefl _ (lt_trans hw2' (lt_trans hlt_wx hx2'))
          · have ⟨_, _, hby0⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ hc0 hc1
              hxy_pair (lt_of_lt_of_le hp.2 hwm) hx1' hx2' hxm
            exact absurd (hby.symm.trans hby0) (by decide)
          · exact lt_irrefl _ (lt_of_lt_of_le hp.2 (le_trans hwm (le_trans hxm hmin_x)))
      · exact hkill_σ hlt_xw hlt_wy
  · rw [hkey_lt, hbx, hby] at hkxy; simp at hkxy
  · rcases hb_ne_one hw0 with hbw | hbw
    · have h1 := hbet.1; rw [hkey_lt, hbx, hbw] at h1; simp at h1
    · have h1 := hbet.1; have h2 := hbet.2
      rw [hkey_lt, hbx, hbw] at h1; rw [hkey_lt, hbw, hby] at h2
      exact hkill_σ (by simpa using h1) (by simpa using h2)

private lemma restack_no_piercing {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) (c w : Fin (2 * (n - 1)))
    (hp : min (foldedCreasePos (crimpAnglesAtOne hn2 α) w)
        (foldedCreasePos (crimpAnglesAtOne hn2 α) (cyclicSucc (by omega) w)) <
        foldedCreasePos (crimpAnglesAtOne hn2 α) c ∧
      foldedCreasePos (crimpAnglesAtOne hn2 α) c <
        max (foldedCreasePos (crimpAnglesAtOne hn2 α) w)
        (foldedCreasePos (crimpAnglesAtOne hn2 α) (cyclicSucc (by omega) w))) :
    ¬ (min (restackKey hn2 α σ (cyclicPred (by omega) c)) (restackKey hn2 α σ c) <
        restackKey hn2 α σ w ∧
      restackKey hn2 α σ w <
        max (restackKey hn2 α σ (cyclicPred (by omega) c)) (restackKey hn2 α σ c)) := by
  let h2n' : 0 < 2 * (n - 1) := by omega
  let u0 : Fin (2 * (n - 1)) := ⟨0, h2n'⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  set key := restackKey hn2 α σ
  obtain ⟨_, hp02, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp03 : foldedCreasePos α ⟨0, by omega⟩ < foldedCreasePos α ⟨3, by omega⟩ :=
    lt_of_lt_of_le (lt_of_le_of_lt hp02 hp21) hp13
  have hsucc0' : cyclicSucc h2n' u0 = u1 := by
    ext; simp [u0, u1, Nat.mod_eq_of_lt (show 1 < 2 * (n - 1) by omega)]
  have hkeep0 : crimpKeepIdx hn2 u0 = ⟨0, by omega⟩ := rfl
  have hkeep1 : crimpKeepIdx hn2 u1 = ⟨3, by omega⟩ := by ext; simp [u1]
  rw [foldedCreasePos_crimpAnglesAtOne, foldedCreasePos_crimpAnglesAtOne,
    foldedCreasePos_crimpAnglesAtOne] at hp
  intro hbet
  obtain ⟨x, y, hx_eq, hy_eq, hxy_pair⟩ : ∃ x y : Fin (2 * (n - 1)),
      key x = min (key (cyclicPred h2n' c)) (key c) ∧
      key y = max (key (cyclicPred h2n' c)) (key c) ∧
      ((x = cyclicPred h2n' c ∧ y = c) ∨ (x = c ∧ y = cyclicPred h2n' c)) := by
    rcases le_total (key (cyclicPred h2n' c)) (key c) with hle | hle
    · exact ⟨cyclicPred h2n' c, c, (min_eq_left hle).symm, (max_eq_right hle).symm, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, cyclicPred h2n' c, (min_eq_right hle).symm, (max_eq_left hle).symm, .inr ⟨rfl, rfl⟩⟩
  rw [← hx_eq, ← hy_eq] at hbet
  have hσ_xy :=
    restack_sigma_lt_of_pair hn2 hpos hK hmin hf1 hf2 hσ hxy_pair (lt_trans hbet.1 hbet.2)
  have hbet_σ : ∀ s : Fin (2 * n), σ (restackSecOf hn2 c x) < σ s →
      σ s < σ (restackSecOf hn2 c y) →
      min (σ (cyclicPred (by omega) (crimpKeepIdx hn2 c))) (σ (crimpKeepIdx hn2 c)) < σ s ∧
        σ s < max (σ (cyclicPred (by omega) (crimpKeepIdx hn2 c))) (σ (crimpKeepIdx hn2 c)) := by
    intro s hs1 hs2
    rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [restackSecOf_pred] at hs1 hσ_xy; rw [restackSecOf_self] at hs2 hσ_xy
      rw [min_eq_left (le_of_lt hσ_xy), max_eq_right (le_of_lt hσ_xy)]; exact ⟨hs1, hs2⟩
    · rw [restackSecOf_self] at hs1 hσ_xy; rw [restackSecOf_pred] at hs2 hσ_xy
      rw [min_eq_right (le_of_lt hσ_xy), max_eq_left (le_of_lt hσ_xy)]; exact ⟨hs1, hs2⟩
  by_cases hw0 : w.val = 0
  · have hw : w = u0 := Fin.ext hw0
    rw [hw] at hbet hp
    rw [hsucc0', hkeep0, hkeep1, min_eq_left (le_of_lt hp03), max_eq_right (le_of_lt hp03)] at hp
    exact restack_no_piercing_w0 hn2 hpos hK hmin hf1 hf2 hσ hxy_pair hbet hp hσ_xy hbet_σ
  · rw [crimpKeepIdx_cyclicSucc hn2 w, ite_eq_right_iff.mpr fun h ↦ absurd h hw0] at hp
    have hkill_σ : σ (restackSecOf hn2 c x) < σ (crimpKeepIdx hn2 w) →
        σ (crimpKeepIdx hn2 w) < σ (restackSecOf hn2 c y) → False :=
      fun h1 h2 ↦ hσ.no_piercing hp (hbet_σ _ h1 h2)
    by_cases hc01 : c = u0 ∨ c = u1
    · exact restack_no_piercing_c01 hn2 hpos hmin hf1 hf2 hσ hw0 hc01 hxy_pair hbet hp hkill_σ
    · push Not at hc01
      exact restack_no_piercing_general hn2 hpos hK hmin hf1 hf2 hσ hw0 hc01.1 hc01.2
        hxy_pair hbet hp hkill_σ

private lemma restack_p0_dich {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {e' z z' : Fin (2 * (n - 1))} (he'0 : e' ≠ ⟨0, by omega⟩) (he'1 : e' ≠ ⟨1, by omega⟩)
    (hzz' : (z = cyclicPred (by omega) e' ∧ z' = e') ∨ (z = e' ∧ z' = cyclicPred (by omega) e'))
    (hpz : foldedCreasePos α (crimpKeepIdx hn2 e') = foldedCreasePos α ⟨0, by omega⟩) :
    (restackBucket hn2 α σ z = 0 ↔ σ (crimpKeepIdx hn2 z) < σ ⟨0, by omega⟩) ∨
    (restackBucket hn2 α σ z = 0 ∧ restackBucket hn2 α σ z' = 0 ∧
      σ ⟨1, by omega⟩ < σ (crimpKeepIdx hn2 z) ∧ σ ⟨1, by omega⟩ < σ (crimpKeepIdx hn2 z')) := by
  obtain ⟨_, hp02, hp21, _⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp01 := lt_of_le_of_lt hp02 hp21
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 := lt_trans hσ01 hσ12
  have hz_mem := hzz'.imp And.left And.left
  have hz0 := restack_ne_zero_of_pair hn2 he'0 he'1 hz_mem
  obtain ⟨hmin_z, _, _, _⟩ := restack_endpoint_props hn2 hpos hK e' z hz_mem hz0
  rw [hpz] at hmin_z
  rcases restackBucket_ne_one hn2 α σ hz0 with h0 | h2
  · rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hz0 h0 with
        hlt0 | ⟨_, _, hge1⟩ | ⟨hgt1, hlt2, hge2⟩
    · left; simp [h0, hlt0]
    · exact absurd (lt_of_lt_of_le hp01 (le_trans hge1 hmin_z)) (lt_irrefl _)
    · right
      have ⟨hz'1, _, hbz'⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ he'0 he'1 hzz'
        (hpz ▸ hp01) hgt1 hlt2 hge2
      exact ⟨h0, hbz', hgt1, hz'1⟩
  · left; simp only [h2, show (2 : Fin 3) ≠ 0 by decide, false_iff, not_lt]
    rcases restackBucket_eq_two_elim hn2 hz0 h2 with hgt2 | ⟨hgt0, _, _⟩ | ⟨hgt1, _, _⟩
    · exact le_of_lt (lt_trans hσ02 hgt2)
    · exact le_of_lt hgt0
    · exact le_of_lt (lt_trans hσ01 hgt1)

private lemma restack_p3_dich {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ)
    {e' z z' : Fin (2 * (n - 1))} (he'0 : e' ≠ ⟨0, by omega⟩) (he'1 : e' ≠ ⟨1, by omega⟩)
    (hzz' : (z = cyclicPred (by omega) e' ∧ z' = e') ∨ (z = e' ∧ z' = cyclicPred (by omega) e'))
    (hpz : foldedCreasePos α (crimpKeepIdx hn2 e') = foldedCreasePos α ⟨3, by omega⟩) :
    (restackBucket hn2 α σ z = 2 ↔ σ ⟨2, by omega⟩ < σ (crimpKeepIdx hn2 z)) ∨
    (restackBucket hn2 α σ z = 2 ∧ restackBucket hn2 α σ z' = 2 ∧
      σ (crimpKeepIdx hn2 z) < σ ⟨1, by omega⟩ ∧ σ (crimpKeepIdx hn2 z') < σ ⟨1, by omega⟩) := by
  obtain ⟨_, _, hp21, hp13⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hp23 := lt_of_lt_of_le hp21 hp13
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hσ02 := lt_trans hσ01 hσ12
  have hz_mem := hzz'.imp And.left And.left
  have hz0 := restack_ne_zero_of_pair hn2 he'0 he'1 hz_mem
  obtain ⟨_, hmax_z, _, _⟩ := restack_endpoint_props hn2 hpos hK e' z hz_mem hz0
  rw [hpz] at hmax_z
  rcases restackBucket_ne_one hn2 α σ hz0 with h0 | h2
  · left; simp only [h0, show (0 : Fin 3) ≠ 2 by decide, false_iff, not_lt]
    rcases restackBucket_eq_zero_elim hn2 hf1 hf2 hσ hz0 h0 with
        hlt0 | ⟨_, hlt1, _⟩ | ⟨_, hlt2, _⟩
    · exact le_of_lt (lt_trans hlt0 hσ02)
    · exact le_of_lt (lt_trans hlt1 hσ12)
    · exact le_of_lt hlt2
  · rcases restackBucket_eq_two_elim hn2 hz0 h2 with hgt2 | ⟨hgt0, hlt1, hle1⟩ | ⟨_, _, hle2⟩
    · left; simp [h2, hgt2]
    · right
      have ⟨_, hz'1, hbz'⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ he'0 he'1 hzz'
        (hpz ▸ hp23) hgt0 hlt1 hle1
      exact ⟨h2, hbz', hlt1, hz'1⟩
    · exact absurd (lt_of_lt_of_le hp23 (le_trans hmax_z hle2)) (lt_irrefl _)

private lemma restack_no_crossing_no_one {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {e₁ e₂ a₁ a₂ d₁ d₂ : Fin (2 * (n - 1))}
    (hev : Even ((crimpKeepIdx hn2 e₁ : ℕ) + (crimpKeepIdx hn2 e₂ : ℕ)))
    (hpe : foldedCreasePos α (crimpKeepIdx hn2 e₁) = foldedCreasePos α (crimpKeepIdx hn2 e₂))
    (ha_pair : (a₁ = cyclicPred (by omega) e₁ ∧ a₂ = e₁) ∨
      (a₁ = e₁ ∧ a₂ = cyclicPred (by omega) e₁))
    (hd_pair : (d₁ = cyclicPred (by omega) e₂ ∧ d₂ = e₂) ∨
      (d₁ = e₂ ∧ d₂ = cyclicPred (by omega) e₂))
    (hcr1 : restackKey hn2 α σ a₁ < restackKey hn2 α σ d₁)
    (hcr2 : restackKey hn2 α σ d₁ < restackKey hn2 α σ a₂)
    (hcr3 : restackKey hn2 α σ a₂ < restackKey hn2 α σ d₂)
    (hkill : σ (restackSecOf hn2 e₁ a₁) < σ (restackSecOf hn2 e₂ d₁) →
      σ (restackSecOf hn2 e₂ d₁) < σ (restackSecOf hn2 e₁ a₂) →
      σ (restackSecOf hn2 e₁ a₂) < σ (restackSecOf hn2 e₂ d₂) → False)
    (hno1 : restackBucket hn2 α σ a₁ ≠ 1 ∧ restackBucket hn2 α σ d₁ ≠ 1 ∧
      restackBucket hn2 α σ a₂ ≠ 1 ∧ restackBucket hn2 α σ d₂ ≠ 1) : False := by
  let h2n' : 0 < 2 * (n - 1) := by omega
  let u0 : Fin (2 * (n - 1)) := ⟨0, h2n'⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  have hkey_lt := restackKey_lt_iff hn2 α σ
  have hb_ne_one := fun {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) ↦ restackBucket_ne_one hn2 α σ hu
  set b := restackBucket hn2 α σ
  obtain ⟨_, _, hp21, _⟩ := foldedCreasePos_one_two_three hn2 hpos hmin
  have hpred1' : cyclicPred h2n' u1 = u0 := by
    ext; simp [u1, u0, cyclicPred_val, show 1 + 2 * (n - 1) - 1 = 2 * (n - 1) by omega]
  have hle_b : ∀ {x y}, restackKey hn2 α σ x < restackKey hn2 α σ y → b x ≤ b y := fun hk ↦ by
    rw [hkey_lt] at hk; rcases hk with h | ⟨h, _⟩ <;> omega
  have hba1_le_d1 := hle_b hcr1; have hbd1_le_a2 := hle_b hcr2; have hba2_le_d2 := hle_b hcr3
  have hσ_a := restack_sigma_lt_of_pair hn2 hpos hK hmin hf1 hf2 hσ ha_pair (lt_trans hcr1 hcr2)
  have hσ_d := restack_sigma_lt_of_pair hn2 hpos hK hmin hf1 hf2 hσ hd_pair (lt_trans hcr2 hcr3)
  have hu0_iff := restackBucket_eq_one_iff hn2 α σ
  have ha1_0 : a₁.val ≠ 0 := fun h ↦ hno1.1 ((hu0_iff a₁).mpr (Fin.ext h))
  have hd1_0 : d₁.val ≠ 0 := fun h ↦ hno1.2.1 ((hu0_iff d₁).mpr (Fin.ext h))
  have ha2_0 : a₂.val ≠ 0 := fun h ↦ hno1.2.2.1 ((hu0_iff a₂).mpr (Fin.ext h))
  have hd2_0 : d₂.val ≠ 0 := fun h ↦ hno1.2.2.2 ((hu0_iff d₂).mpr (Fin.ext h))
  have hne01 : ∀ {e x y : Fin (2 * (n - 1))},
      ((x = cyclicPred h2n' e ∧ y = e) ∨ (x = e ∧ y = cyclicPred h2n' e)) →
      x.val ≠ 0 → y.val ≠ 0 → e ≠ u0 ∧ e ≠ u1 := fun hpair hx hy ↦
    ⟨fun h ↦ by
      subst h
      exact hpair.elim (fun p ↦ hy (congrArg Fin.val p.2)) (fun p ↦ hx (congrArg Fin.val p.1)),
     fun h ↦ by
      subst h; rw [hpred1'] at hpair
      exact hpair.elim (fun p ↦ hx (congrArg Fin.val p.1)) (fun p ↦ hy (congrArg Fin.val p.2))⟩
  obtain ⟨he1_ne0, he1_ne1⟩ := hne01 ha_pair ha1_0 ha2_0
  obtain ⟨he2_ne0, he2_ne1⟩ := hne01 hd_pair hd1_0 hd2_0
  have hsec1 := restackSecOf_of_ne_one hn2 (show e₁.val ≠ 1 from fun h ↦ he1_ne1 (Fin.ext h))
  have hsec2 := restackSecOf_of_ne_one hn2 (show e₂.val ≠ 1 from fun h ↦ he2_ne1 (Fin.ext h))
  have hσ_of_same : ∀ x y, b x = b y → restackKey hn2 α σ x < restackKey hn2 α σ y →
      σ (crimpKeepIdx hn2 x) < σ (crimpKeepIdx hn2 y) := fun x y hbe hk ↦ by
    rw [hkey_lt, hbe] at hk; simpa using hk
  have ha1_mem := ha_pair.imp And.left And.left
  have ha2_mem := ha_pair.symm.imp And.right And.right
  have hd1_mem := hd_pair.imp And.left And.left
  have hd2_mem := hd_pair.symm.imp And.right And.right
  have ha_pair_rev := ha_pair.symm.imp And.symm And.symm
  have hd_pair_rev := hd_pair.symm.imp And.symm And.symm
  rw [hsec1, hsec1, hsec2, hsec2] at hkill
  rw [hsec1, hsec1] at hσ_a; rw [hsec2, hsec2] at hσ_d
  rcases hb_ne_one ha1_0 with hba1 | hba1 <;> rcases hb_ne_one hd1_0 with hbd1 | hbd1 <;>
    rcases hb_ne_one ha2_0 with hba2 | hba2 <;> rcases hb_ne_one hd2_0 with hbd2 | hbd2 <;>
    try
      rw [hba1, hbd1] at hba1_le_d1; rw [hbd1, hba2] at hbd1_le_a2
      rw [hba2, hbd2] at hba2_le_d2; omega
  · exact hkill (hσ_of_same _ _ (hba1.trans hbd1.symm) hcr1)
      (hσ_of_same _ _ (hbd1.trans hba2.symm) hcr2) (hσ_of_same _ _ (hba2.trans hbd2.symm) hcr3)
  · have h1 := hσ_of_same a₁ d₁ (hba1.trans hbd1.symm) hcr1
    have h2 := hσ_of_same d₁ a₂ (hbd1.trans hba2.symm) hcr2
    have hne : σ (crimpKeepIdx hn2 a₂) ≠ σ (crimpKeepIdx hn2 d₂) := fun h ↦ by
      have := crimpKeepIdx_injective hn2 (σ.injective h); subst this; exact lt_irrefl _ hcr3
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact hkill h1 h2 h3
    · obtain ⟨hd20, hd21, hd2m, ha21, ha22, ha2m⟩ :=
        restack_pair_two_zero hn2 hpos hK hf1 hf2 hσ hd2_mem ha2_mem hd2_0 ha2_0
          (by rwa [add_comm]) hpe.symm hbd2 hba2 h3
      rcases lt_or_eq_of_le
          (le_trans ha2m (restack_endpoint_props hn2 hpos hK e₁ a₂ ha2_mem ha2_0).1)
          with hgt2 | heq2
      · have ⟨_, _, hbd1_2⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ he2_ne0 he2_ne1
          hd_pair_rev (hpe ▸ hgt2) hd20 hd21 hd2m
        exact absurd (hbd1.symm.trans hbd1_2) (by decide)
      · have ⟨ha1_gt1, _, _⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ he1_ne0 he1_ne1
          ha_pair_rev (heq2 ▸ hp21) ha21 ha22 ha2m
        exact lt_irrefl _ (lt_trans ha1_gt1 (lt_trans h1 (lt_trans hσ_d hd21)))
  · have h1 := hσ_of_same a₁ d₁ (hba1.trans hbd1.symm) hcr1
    have h3 := hσ_of_same a₂ d₂ (hba2.trans hbd2.symm) hcr3
    have hne : σ (crimpKeepIdx hn2 d₁) ≠ σ (crimpKeepIdx hn2 a₂) := fun h ↦ by
      have := crimpKeepIdx_injective hn2 (σ.injective h); subst this; exact lt_irrefl _ hcr2
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact hkill h1 h2 h3
    · obtain ⟨ha20, ha21, ha2m, hd11, hd12, hd1m⟩ :=
        restack_pair_two_zero hn2 hpos hK hf1 hf2 hσ ha2_mem hd1_mem ha2_0 hd1_0
          hev hpe hba2 hbd1 h2
      rcases lt_or_eq_of_le
          (le_trans hd1m (restack_endpoint_props hn2 hpos hK e₂ d₁ hd1_mem hd1_0).1)
          with hgt2 | heq2
      · have ⟨_, _, hba1_2⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ he1_ne0 he1_ne1
          ha_pair_rev (hpe.symm ▸ hgt2) ha20 ha21 ha2m
        exact absurd (hba1.symm.trans hba1_2) (by decide)
      · have ⟨_, _, hbd2_0⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ he2_ne0 he2_ne1
          hd_pair (heq2 ▸ hp21) hd11 hd12 hd1m
        exact absurd (hbd2.symm.trans hbd2_0) (by decide)
  · have h2 := hσ_of_same d₁ a₂ (hbd1.trans hba2.symm) hcr2
    have h3 := hσ_of_same a₂ d₂ (hba2.trans hbd2.symm) hcr3
    have hne : σ (crimpKeepIdx hn2 a₁) ≠ σ (crimpKeepIdx hn2 d₁) := fun h ↦ by
      have := crimpKeepIdx_injective hn2 (σ.injective h); subst this; exact lt_irrefl _ hcr1
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hkill h1 h2 h3
    · obtain ⟨hd10, hd11, hd1m, ha11, ha12, ha1m⟩ :=
        restack_pair_two_zero hn2 hpos hK hf1 hf2 hσ hd1_mem ha1_mem hd1_0 ha1_0
          (by rwa [add_comm]) hpe.symm hbd1 hba1 h1
      rcases lt_or_eq_of_le
          (le_trans (restack_endpoint_props hn2 hpos hK e₂ d₁ hd1_mem hd1_0).2.1 hd1m)
          with hlt1 | heq1
      · have ⟨_, _, hba2_0⟩ := restack_G2R_lock hn2 hpos hK hmin hf1 hf2 hσ he1_ne0 he1_ne1
          ha_pair (hpe ▸ hlt1) ha11 ha12 ha1m
        exact absurd (hba2.symm.trans hba2_0) (by decide)
      · have ⟨_, hd2_lt1, _⟩ := restack_G1L_lock hn2 hpos hK hmin hf1 hf2 hσ he2_ne0 he2_ne1
          hd_pair (heq1 ▸ hp21) hd10 hd11 hd1m
        exact lt_irrefl _ (lt_trans (lt_trans ha11 hσ_a) (lt_trans h3 hd2_lt1))
  · exact hkill (hσ_of_same _ _ (hba1.trans hbd1.symm) hcr1)
      (hσ_of_same _ _ (hbd1.trans hba2.symm) hcr2) (hσ_of_same _ _ (hba2.trans hbd2.symm) hcr3)

omit [IsOrderedAddMonoid R] in
private lemma restack_crossing_same_b {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {σ : Equiv.Perm (Fin (2 * n))} (e x e' y : Fin (2 * (n - 1)))
    (hb_eq : restackBucket hn2 α σ x = restackBucket hn2 α σ y)
    (hklt : restackKey hn2 α σ x < restackKey hn2 α σ y) :
    σ (restackSecOf hn2 e x) < σ (restackSecOf hn2 e' y) := by
  let u0 : Fin (2 * (n - 1)) := ⟨0, by omega⟩
  rw [restackKey_lt_iff, hb_eq] at hklt
  have hσlt : σ (crimpKeepIdx hn2 x) < σ (crimpKeepIdx hn2 y) := by simpa using hklt
  have hx0 : x.val ≠ 0 := fun hx0 ↦ by
    have hx_u0 : x = u0 := Fin.ext hx0
    have hy_u0 := (restackBucket_eq_one_iff hn2 α σ y).mp
      (hb_eq.symm.trans (hx_u0 ▸ restackBucket_zero hn2 α σ))
    rw [hx_u0, hy_u0] at hσlt; exact lt_irrefl _ hσlt
  have hy0 : y.val ≠ 0 := fun hy0 ↦ by
    have hy_u0 : y = u0 := Fin.ext hy0
    exact hx0 (congrArg Fin.val ((restackBucket_eq_one_iff hn2 α σ x).mp
      (hb_eq.trans (hy_u0 ▸ restackBucket_zero hn2 α σ))))
  rw [restackSecOf_of_x_ne_zero hn2 _ hx0, restackSecOf_of_x_ne_zero hn2 _ hy0]; exact hσlt

private lemma restack_crossing_b1_mid {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {e_u e' u z₁ z₂ : Fin (2 * (n - 1))}
    (hu_eq : u = ⟨0, by omega⟩) (heu : e_u = ⟨0, by omega⟩ ∨ e_u = ⟨1, by omega⟩)
    (he'0 : e' ≠ ⟨0, by omega⟩) (he'1 : e' ≠ ⟨1, by omega⟩)
    (hpe : foldedCreasePos α (crimpKeepIdx hn2 e') = foldedCreasePos α (crimpKeepIdx hn2 e_u))
    (hzz : (z₁ = cyclicPred (by omega) e' ∧ z₂ = e') ∨ (z₁ = e' ∧ z₂ = cyclicPred (by omega) e'))
    (hz1_0 : z₁.val ≠ 0) (hz2_0 : z₂.val ≠ 0)
    (hb1 : restackBucket hn2 α σ z₁ = 0) (hb2 : restackBucket hn2 α σ z₂ = 2) :
    σ (restackSecOf hn2 e' z₁) < σ (restackSecOf hn2 e_u u) ∧
      σ (restackSecOf hn2 e_u u) < σ (restackSecOf hn2 e' z₂) := by
  subst hu_eq
  have hkeep0 : crimpKeepIdx hn2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
  have hkeep1 : crimpKeepIdx hn2 ⟨1, by omega⟩ = ⟨3, by omega⟩ := by ext; simp
  have hsec1 := restackSecOf_of_ne_one hn2 (show e'.val ≠ 1 from fun h ↦ he'1 (Fin.ext h)) z₁
  have hsec2 := restackSecOf_of_ne_one hn2 (show e'.val ≠ 1 from fun h ↦ he'1 (Fin.ext h)) z₂
  have hzz_rev := hzz.symm.imp And.symm And.symm
  rcases heu with rfl | rfl
  · rcases restack_p0_dich hn2 hpos hK hmin hf1 hf2 hσ he'0 he'1 hzz
        (hpe.trans (by rw [hkeep0])) with h1 | ⟨_, h0, _, _⟩
    · rcases restack_p0_dich hn2 hpos hK hmin hf1 hf2 hσ he'0 he'1 hzz_rev
          (hpe.trans (by rw [hkeep0])) with h2 | ⟨h0, _, _, _⟩
      · exact ⟨by rw [hsec1, restackSecOf_self, hkeep0]; exact h1.mp hb1,
          by rw [restackSecOf_self, hkeep0, hsec2]
             exact lt_of_le_of_ne (not_lt.mp fun h ↦ absurd (h2.mpr h) (by rw [hb2]; decide))
               (restack_kept_ne_012 hn2 σ hz2_0).1.symm⟩
      · exact absurd (hb2.symm.trans h0) (by decide)
    · exact absurd (hb2.symm.trans h0) (by decide)
  · rcases restack_p3_dich hn2 hpos hK hmin hf1 hf2 hσ he'0 he'1 hzz
        (hpe.trans (by rw [hkeep1])) with h1 | ⟨h2, _, _, _⟩
    · rcases restack_p3_dich hn2 hpos hK hmin hf1 hf2 hσ he'0 he'1 hzz_rev
          (hpe.trans (by rw [hkeep1])) with h2 | ⟨_, h2, _, _⟩
      · exact ⟨by rw [hsec1, restackSecOf_one_zero]
                  exact lt_of_le_of_ne (not_lt.mp fun h ↦ absurd (h1.mpr h) (by rw [hb1]; decide))
                    (restack_kept_ne_012 hn2 σ hz1_0).2.2,
          by rw [restackSecOf_one_zero, hsec2]; exact h2.mp hb2⟩
      · exact absurd (hb1.symm.trans h2) (by decide)
    · exact absurd (hb1.symm.trans h2) (by decide)

private lemma restack_no_crossing_some_one_outer {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {e₁ e₂ a₁ a₂ d₁ d₂ : Fin (2 * (n - 1))}
    (hpe : foldedCreasePos α (crimpKeepIdx hn2 e₁) = foldedCreasePos α (crimpKeepIdx hn2 e₂))
    (ha_pair : (a₁ = cyclicPred (by omega) e₁ ∧ a₂ = e₁) ∨
      (a₁ = e₁ ∧ a₂ = cyclicPred (by omega) e₁))
    (hd_pair : (d₁ = cyclicPred (by omega) e₂ ∧ d₂ = e₂) ∨
      (d₁ = e₂ ∧ d₂ = cyclicPred (by omega) e₂))
    (hcr1 : restackKey hn2 α σ a₁ < restackKey hn2 α σ d₁)
    (hcr2 : restackKey hn2 α σ d₁ < restackKey hn2 α σ a₂)
    (hcr3 : restackKey hn2 α σ a₂ < restackKey hn2 α σ d₂)
    (hkill : σ (restackSecOf hn2 e₁ a₁) < σ (restackSecOf hn2 e₂ d₁) →
      σ (restackSecOf hn2 e₂ d₁) < σ (restackSecOf hn2 e₁ a₂) →
      σ (restackSecOf hn2 e₁ a₂) < σ (restackSecOf hn2 e₂ d₂) → False)
    (hnot_both_01 : ¬ ((e₁ = ⟨0, by omega⟩ ∨ e₁ = ⟨1, by omega⟩) ∧
      (e₂ = ⟨0, by omega⟩ ∨ e₂ = ⟨1, by omega⟩)))
    (houter : restackBucket hn2 α σ a₁ = 1 ∨ restackBucket hn2 α σ d₂ = 1) : False := by
  let h2n' : 0 < 2 * (n - 1) := by omega
  let u0 : Fin (2 * (n - 1)) := ⟨0, h2n'⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  let ulast : Fin (2 * (n - 1)) := ⟨2 * (n - 1) - 1, by omega⟩
  have hkey_lt := restackKey_lt_iff hn2 α σ
  have hb_ne_one := fun {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) ↦ restackBucket_ne_one hn2 α σ hu
  have hb_last : restackBucket hn2 α σ ulast = 0 ↔ σ (crimpKeepIdx hn2 ulast) < σ ⟨0, by omega⟩ :=
    restackBucket_ulast_iff hn2 hpos hmin hf1 hf2 hσ
  have hb_u1 : restackBucket hn2 α σ u1 = 2 ↔ σ ⟨2, by omega⟩ < σ ⟨3, by omega⟩ :=
    restackBucket_u1_iff hn2 hpos hmin hf1 hf2 hσ
  set b := restackBucket hn2 α σ
  obtain ⟨hσ01, hσ12⟩ := restack_valley_order hn2 hf1 hf2 hσ
  have hpred0' : cyclicPred h2n' u0 = ulast := by ext; simp [u0, ulast]
  have hpred1' : cyclicPred h2n' u1 = u0 := by
    ext; simp [u1, u0, cyclicPred_val, show 1 + 2 * (n - 1) - 1 = 2 * (n - 1) by omega]
  have hkeep0 : crimpKeepIdx hn2 u0 = ⟨0, by omega⟩ := rfl
  have hkeep1 : crimpKeepIdx hn2 u1 = ⟨3, by omega⟩ := by ext; simp [u1]
  have hle_b : ∀ {x y}, restackKey hn2 α σ x < restackKey hn2 α σ y → b x ≤ b y := fun hk ↦ by
    rw [hkey_lt] at hk; rcases hk with h | ⟨h, _⟩ <;> omega
  have hba1_le_d1 := hle_b hcr1; have hbd1_le_a2 := hle_b hcr2; have hba2_le_d2 := hle_b hcr3
  have hu0_iff := restackBucket_eq_one_iff hn2 α σ
  have he_of_u0 : ∀ e, u0 = cyclicPred h2n' e ∨ u0 = e → e = u0 ∨ e = u1 := restack_e_of_u0 hn2
  rcases houter with hba1 | hbd2
  · have ha1_u0 : a₁ = u0 := (hu0_iff a₁).mp hba1
    have he1_01 : e₁ = u0 ∨ e₁ = u1 := he_of_u0 e₁ (ha1_u0 ▸ ha_pair.imp And.left And.left)
    have he2_ne0 : e₂ ≠ u0 := fun h ↦ hnot_both_01 ⟨he1_01, Or.inl h⟩
    have he2_ne1 : e₂ ≠ u1 := fun h ↦ hnot_both_01 ⟨he1_01, Or.inr h⟩
    have hd1_ne0 : d₁.val ≠ 0 := fun h ↦
      hnot_both_01 ⟨he1_01, he_of_u0 e₂ ((Fin.ext h : d₁ = u0) ▸ hd_pair.imp And.left And.left)⟩
    have ha2_ne0 : a₂.val ≠ 0 := fun h ↦
      lt_irrefl _ (ha1_u0 ▸ (Fin.ext h : a₂ = u0) ▸ lt_trans hcr1 hcr2)
    have hd2_ne0 : d₂.val ≠ 0 := fun h ↦ hnot_both_01
      ⟨he1_01, he_of_u0 e₂ ((Fin.ext h : d₂ = u0) ▸ hd_pair.symm.imp And.right And.right)⟩
    have hbd1 : b d₁ = 2 := (hb_ne_one hd1_ne0).resolve_left fun h ↦ by
      rw [hba1, h] at hba1_le_d1; omega
    have hba2 : b a₂ = 2 := (hb_ne_one ha2_ne0).resolve_left fun h ↦ by
      rw [hbd1, h] at hbd1_le_a2; omega
    have hbd2 : b d₂ = 2 := (hb_ne_one hd2_ne0).resolve_left fun h ↦ by
      rw [hba2, h] at hba2_le_d2; omega
    have h2 := restack_crossing_same_b hn2 e₂ d₁ e₁ a₂ (hbd1.trans hba2.symm) hcr2
    have h3 := restack_crossing_same_b hn2 e₁ a₂ e₂ d₂ (hba2.trans hbd2.symm) hcr3
    have hsec_d1 := restackSecOf_of_ne_one hn2 (show e₂.val ≠ 1 from fun h ↦ he2_ne1 (Fin.ext h)) d₁
    rcases he1_01 with rfl | rfl
    · rcases restack_p0_dich hn2 hpos hK hmin hf1 hf2 hσ he2_ne0 he2_ne1 hd_pair
          (hpe.symm.trans (by rw [hkeep0])) with hdich | ⟨h0, _, _, _⟩
      · exact hkill (by
          rw [ha1_u0, restackSecOf_self, hkeep0, hsec_d1]
          exact lt_of_le_of_ne
            (not_lt.mp fun h ↦ absurd (hdich.mpr h) (by change b d₁ ≠ 0; rw [hbd1]; decide))
            (restack_kept_ne_012 hn2 σ hd1_ne0).1.symm) h2 h3
      · exact absurd (hbd1.symm.trans h0) (by decide)
    · rcases restack_p3_dich hn2 hpos hK hmin hf1 hf2 hσ he2_ne0 he2_ne1 hd_pair
          (hpe.symm.trans (by rw [hkeep1])) with hdich | ⟨_, _, _, hd2_lt1⟩
      · exact hkill (by rw [ha1_u0, restackSecOf_one_zero, hsec_d1]; exact hdich.mp hbd1) h2 h3
      · have ha2_eq : a₂ = u1 := by
          rcases ha_pair with ⟨_, rfl⟩ | ⟨rfl, h⟩; · rfl
          · rw [hpred1'] at h; exact absurd (ha1_u0.trans h.symm)
              (fun h' ↦ lt_irrefl _ (h' ▸ lt_trans hcr1 hcr2))
        have hsec_d2 :=
          restackSecOf_of_ne_one hn2 (show e₂.val ≠ 1 from fun h ↦ he2_ne1 (Fin.ext h)) d₂
        rw [ha2_eq, restackSecOf_self, hkeep1, hsec_d2] at h3
        exact lt_irrefl _ (lt_trans (lt_trans hσ12 (hb_u1.mp (ha2_eq ▸ hba2)))
          (lt_trans h3 hd2_lt1))
  · have hd2_u0 : d₂ = u0 := (hu0_iff d₂).mp hbd2
    have he2_01 : e₂ = u0 ∨ e₂ = u1 := he_of_u0 e₂ (hd2_u0 ▸ hd_pair.symm.imp And.right And.right)
    have he1_ne0 : e₁ ≠ u0 := fun h ↦ hnot_both_01 ⟨Or.inl h, he2_01⟩
    have he1_ne1 : e₁ ≠ u1 := fun h ↦ hnot_both_01 ⟨Or.inr h, he2_01⟩
    have ha1_ne0 : a₁.val ≠ 0 := fun h ↦
      hnot_both_01 ⟨he_of_u0 e₁ ((Fin.ext h : a₁ = u0) ▸ ha_pair.imp And.left And.left), he2_01⟩
    have hd1_ne0 : d₁.val ≠ 0 := fun h ↦
      lt_irrefl _ (hd2_u0 ▸ (Fin.ext h : d₁ = u0) ▸ lt_trans hcr2 hcr3)
    have ha2_ne0 : a₂.val ≠ 0 := fun h ↦ hnot_both_01
      ⟨he_of_u0 e₁ ((Fin.ext h : a₂ = u0) ▸ ha_pair.symm.imp And.right And.right), he2_01⟩
    have hba1 : b a₁ = 0 := (hb_ne_one ha1_ne0).resolve_right fun h ↦ by
      have hle := le_trans hba1_le_d1 (le_trans hbd1_le_a2 hba2_le_d2); rw [h, hbd2] at hle; omega
    have hbd1 : b d₁ = 0 := (hb_ne_one hd1_ne0).resolve_right fun h ↦ by
      have hle := le_trans hbd1_le_a2 hba2_le_d2; rw [h, hbd2] at hle; omega
    have hba2 : b a₂ = 0 := (hb_ne_one ha2_ne0).resolve_right fun h ↦ by
      rw [h, hbd2] at hba2_le_d2; omega
    have h1 := restack_crossing_same_b hn2 e₁ a₁ e₂ d₁ (hba1.trans hbd1.symm) hcr1
    have h2 := restack_crossing_same_b hn2 e₂ d₁ e₁ a₂ (hbd1.trans hba2.symm) hcr2
    have hsec_a2 := restackSecOf_of_ne_one hn2 (show e₁.val ≠ 1 from fun h ↦ he1_ne1 (Fin.ext h)) a₂
    have ha_pair_rev := ha_pair.symm.imp And.symm And.symm
    rcases he2_01 with rfl | rfl
    · rcases restack_p0_dich hn2 hpos hK hmin hf1 hf2 hσ he1_ne0 he1_ne1 ha_pair_rev
          (hpe.trans (by rw [hkeep0])) with hdich | ⟨_, _, _, ha1_gt1⟩
      · exact hkill h1 h2 (by rw [hsec_a2, hd2_u0, restackSecOf_self, hkeep0]; exact hdich.mp hba2)
      · have hd1_eq : d₁ = ulast := by
          rcases hd_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hpred0'
          · exact absurd (hd2_u0 ▸ lt_trans hcr2 hcr3) (lt_irrefl _)
        have hsec_a1 :=
          restackSecOf_of_ne_one hn2 (show e₁.val ≠ 1 from fun h ↦ he1_ne1 (Fin.ext h)) a₁
        have hsec_d1 : restackSecOf hn2 u0 d₁ = crimpKeepIdx hn2 ulast := by
          rw [hd1_eq]; exact restackSecOf_of_ne_one hn2 (by simp) ulast
        rw [hsec_a1, hsec_d1] at h1
        exact lt_irrefl _ (lt_trans (lt_trans hσ01 ha1_gt1)
          (lt_trans h1 (hb_last.mp (hd1_eq ▸ hbd1))))
    · rcases restack_p3_dich hn2 hpos hK hmin hf1 hf2 hσ he1_ne0 he1_ne1 ha_pair_rev
          (hpe.trans (by rw [hkeep1])) with hdich | ⟨h2', _, _, _⟩
      · have hsec_d2 : restackSecOf hn2 u1 d₂ = ⟨2, by omega⟩ := by
          rw [hd2_u0]; exact restackSecOf_one_zero hn2
        exact hkill h1 h2 (by
          rw [hsec_a2, hsec_d2]
          exact lt_of_le_of_ne
            (not_lt.mp fun h ↦ absurd (hdich.mpr h) (by change b a₂ ≠ 2; rw [hba2]; decide))
            (restack_kept_ne_012 hn2 σ ha2_ne0).2.2)
      · exact absurd (hba2.symm.trans h2') (by decide)

private lemma restack_no_crossing_some_one {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {e₁ e₂ a₁ a₂ d₁ d₂ : Fin (2 * (n - 1))}
    (he12_ne : e₁ ≠ e₂)
    (hev : Even ((crimpKeepIdx hn2 e₁ : ℕ) + (crimpKeepIdx hn2 e₂ : ℕ)))
    (hpe : foldedCreasePos α (crimpKeepIdx hn2 e₁) = foldedCreasePos α (crimpKeepIdx hn2 e₂))
    (ha_pair : (a₁ = cyclicPred (by omega) e₁ ∧ a₂ = e₁) ∨
      (a₁ = e₁ ∧ a₂ = cyclicPred (by omega) e₁))
    (hd_pair : (d₁ = cyclicPred (by omega) e₂ ∧ d₂ = e₂) ∨
      (d₁ = e₂ ∧ d₂ = cyclicPred (by omega) e₂))
    (hcr1 : restackKey hn2 α σ a₁ < restackKey hn2 α σ d₁)
    (hcr2 : restackKey hn2 α σ d₁ < restackKey hn2 α σ a₂)
    (hcr3 : restackKey hn2 α σ a₂ < restackKey hn2 α σ d₂)
    (hkill : σ (restackSecOf hn2 e₁ a₁) < σ (restackSecOf hn2 e₂ d₁) →
      σ (restackSecOf hn2 e₂ d₁) < σ (restackSecOf hn2 e₁ a₂) →
      σ (restackSecOf hn2 e₁ a₂) < σ (restackSecOf hn2 e₂ d₂) → False)
    (hsome1 : restackBucket hn2 α σ a₁ = 1 ∨ restackBucket hn2 α σ d₁ = 1 ∨
      restackBucket hn2 α σ a₂ = 1 ∨ restackBucket hn2 α σ d₂ = 1) : False := by
  let u0 : Fin (2 * (n - 1)) := ⟨0, by omega⟩
  let u1 : Fin (2 * (n - 1)) := ⟨1, by omega⟩
  have hkey_lt := restackKey_lt_iff hn2 α σ
  have hb_ne_one := fun {u : Fin (2 * (n - 1))} (hu : u.val ≠ 0) ↦ restackBucket_ne_one hn2 α σ hu
  set b := restackBucket hn2 α σ
  have hkeep0 : crimpKeepIdx hn2 u0 = ⟨0, by omega⟩ := rfl
  have hkeep1 : crimpKeepIdx hn2 u1 = ⟨3, by omega⟩ := by ext; simp [u1]
  have hle_b : ∀ {x y}, restackKey hn2 α σ x < restackKey hn2 α σ y → b x ≤ b y := fun hk ↦ by
    rw [hkey_lt] at hk; rcases hk with h | ⟨h, _⟩ <;> omega
  have hba1_le_d1 := hle_b hcr1; have hbd1_le_a2 := hle_b hcr2; have hba2_le_d2 := hle_b hcr3
  have hu0_iff := restackBucket_eq_one_iff hn2 α σ
  have he_of_u0 : ∀ e, u0 = cyclicPred (by omega) e ∨ u0 = e → e = u0 ∨ e = u1 :=
    restack_e_of_u0 hn2
  have hnot_both_01 : ¬ ((e₁ = u0 ∨ e₁ = u1) ∧ (e₂ = u0 ∨ e₂ = u1)) := by
    rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact he12_ne rfl
    · rw [hkeep0, hkeep1] at hev; exact absurd hev (by change ¬ Even (0 + 3); decide)
    · rw [hkeep0, hkeep1] at hev; exact absurd hev (by change ¬ Even (3 + 0); decide)
    · exact he12_ne rfl
  rcases hsome1 with hba1 | hbd1 | hba2 | hbd2
  · exact restack_no_crossing_some_one_outer hn2 hpos hK hmin hf1 hf2 hσ hpe ha_pair hd_pair
      hcr1 hcr2 hcr3 hkill hnot_both_01 (Or.inl hba1)
  · have hd1_u0 : d₁ = u0 := (hu0_iff d₁).mp hbd1
    have he2_01 : e₂ = u0 ∨ e₂ = u1 := he_of_u0 e₂ (hd1_u0 ▸ hd_pair.imp And.left And.left)
    have he1_ne0 : e₁ ≠ u0 := fun h ↦ hnot_both_01 ⟨Or.inl h, he2_01⟩
    have he1_ne1 : e₁ ≠ u1 := fun h ↦ hnot_both_01 ⟨Or.inr h, he2_01⟩
    have ha1_ne0 : a₁.val ≠ 0 := fun h ↦
      hnot_both_01 ⟨he_of_u0 e₁ ((Fin.ext h : a₁ = u0) ▸ ha_pair.imp And.left And.left), he2_01⟩
    have ha2_ne0 : a₂.val ≠ 0 := fun h ↦ hnot_both_01
      ⟨he_of_u0 e₁ ((Fin.ext h : a₂ = u0) ▸ ha_pair.symm.imp And.right And.right), he2_01⟩
    have hd2_ne0 : d₂.val ≠ 0 := fun h ↦
      lt_irrefl _ (hd1_u0 ▸ (Fin.ext h : d₂ = u0) ▸ lt_trans hcr2 hcr3)
    have hba1 : b a₁ = 0 := (hb_ne_one ha1_ne0).resolve_right fun h ↦ by
      rw [h, hbd1] at hba1_le_d1; omega
    have hba2 : b a₂ = 2 := (hb_ne_one ha2_ne0).resolve_left fun h ↦ by
      rw [hbd1, h] at hbd1_le_a2; omega
    have hbd2 : b d₂ = 2 := (hb_ne_one hd2_ne0).resolve_left fun h ↦ by
      rw [hba2, h] at hba2_le_d2; omega
    obtain ⟨h1, h2⟩ := restack_crossing_b1_mid hn2 hpos hK hmin hf1 hf2 hσ hd1_u0 he2_01
      he1_ne0 he1_ne1 hpe ha_pair ha1_ne0 ha2_ne0 hba1 hba2
    exact hkill h1 h2 (restack_crossing_same_b hn2 e₁ a₂ e₂ d₂ (hba2.trans hbd2.symm) hcr3)
  · have ha2_u0 : a₂ = u0 := (hu0_iff a₂).mp hba2
    have he1_01 : e₁ = u0 ∨ e₁ = u1 := he_of_u0 e₁ (ha2_u0 ▸ ha_pair.symm.imp And.right And.right)
    have he2_ne0 : e₂ ≠ u0 := fun h ↦ hnot_both_01 ⟨he1_01, Or.inl h⟩
    have he2_ne1 : e₂ ≠ u1 := fun h ↦ hnot_both_01 ⟨he1_01, Or.inr h⟩
    have ha1_ne0 : a₁.val ≠ 0 := fun h ↦
      lt_irrefl _ (ha2_u0 ▸ (Fin.ext h : a₁ = u0) ▸ lt_trans hcr1 hcr2)
    have hd1_ne0 : d₁.val ≠ 0 := fun h ↦
      hnot_both_01 ⟨he1_01, he_of_u0 e₂ ((Fin.ext h : d₁ = u0) ▸ hd_pair.imp And.left And.left)⟩
    have hd2_ne0 : d₂.val ≠ 0 := fun h ↦ hnot_both_01
      ⟨he1_01, he_of_u0 e₂ ((Fin.ext h : d₂ = u0) ▸ hd_pair.symm.imp And.right And.right)⟩
    have hba1 : b a₁ = 0 := (hb_ne_one ha1_ne0).resolve_right fun h ↦ by
      have hle := le_trans hba1_le_d1 hbd1_le_a2; rw [h, hba2] at hle; omega
    have hbd1 : b d₁ = 0 := (hb_ne_one hd1_ne0).resolve_right fun h ↦ by
      rw [h, hba2] at hbd1_le_a2; omega
    have hbd2 : b d₂ = 2 := (hb_ne_one hd2_ne0).resolve_left fun h ↦ by
      rw [hba2, h] at hba2_le_d2; omega
    obtain ⟨h2, h3⟩ := restack_crossing_b1_mid hn2 hpos hK hmin hf1 hf2 hσ ha2_u0 he1_01
      he2_ne0 he2_ne1 hpe.symm hd_pair hd1_ne0 hd2_ne0 hbd1 hbd2
    exact hkill (restack_crossing_same_b hn2 e₁ a₁ e₂ d₁ (hba1.trans hbd1.symm) hcr1) h2 h3
  · exact restack_no_crossing_some_one_outer hn2 hpos hK hmin hf1 hf2 hσ hpe ha_pair hd_pair
      hcr1 hcr2 hcr3 hkill hnot_both_01 (Or.inr hbd2)

private lemma restack_no_crossing_ordered {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) {e₁ e₂ : Fin (2 * (n - 1))}
    (hev : Even ((crimpKeepIdx hn2 e₁ : ℕ) + (crimpKeepIdx hn2 e₂ : ℕ)))
    (hpe : foldedCreasePos α (crimpKeepIdx hn2 e₁) = foldedCreasePos α (crimpKeepIdx hn2 e₂))
    (hcr1 : min (restackKey hn2 α σ (cyclicPred (by omega) e₁)) (restackKey hn2 α σ e₁) <
      min (restackKey hn2 α σ (cyclicPred (by omega) e₂)) (restackKey hn2 α σ e₂))
    (hcr2 : min (restackKey hn2 α σ (cyclicPred (by omega) e₂)) (restackKey hn2 α σ e₂) <
      max (restackKey hn2 α σ (cyclicPred (by omega) e₁)) (restackKey hn2 α σ e₁))
    (hcr3 : max (restackKey hn2 α σ (cyclicPred (by omega) e₁)) (restackKey hn2 α σ e₁) <
      max (restackKey hn2 α σ (cyclicPred (by omega) e₂)) (restackKey hn2 α σ e₂)) : False := by
  let h2n' : 0 < 2 * (n - 1) := by omega
  set key := restackKey hn2 α σ
  have he12_ne : e₁ ≠ e₂ := fun h ↦ by subst h; exact lt_irrefl _ hcr1
  have hex_sorted : ∀ e : Fin (2 * (n - 1)), ∃ x₁ x₂ : Fin (2 * (n - 1)),
      key x₁ = min (key (cyclicPred h2n' e)) (key e) ∧
      key x₂ = max (key (cyclicPred h2n' e)) (key e) ∧
      ((x₁ = cyclicPred h2n' e ∧ x₂ = e) ∨ (x₁ = e ∧ x₂ = cyclicPred h2n' e)) := fun e ↦ by
    rcases le_total (key (cyclicPred h2n' e)) (key e) with hle | hle
    · exact ⟨cyclicPred h2n' e, e, (min_eq_left hle).symm, (max_eq_right hle).symm, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, cyclicPred h2n' e, (min_eq_right hle).symm, (max_eq_left hle).symm, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨a₁, a₂, ha1_eq, ha2_eq, ha_pair⟩ := hex_sorted e₁
  obtain ⟨d₁, d₂, hd1_eq, hd2_eq, hd_pair⟩ := hex_sorted e₂
  rw [← ha1_eq, ← hd1_eq] at hcr1; rw [← hd1_eq, ← ha2_eq] at hcr2; rw [← ha2_eq, ← hd2_eq] at hcr3
  have hσ_a := restack_sigma_lt_of_pair hn2 hpos hK hmin hf1 hf2 hσ ha_pair (lt_trans hcr1 hcr2)
  have hσ_d := restack_sigma_lt_of_pair hn2 hpos hK hmin hf1 hf2 hσ hd_pair (lt_trans hcr2 hcr3)
  have hsec_pair : ∀ (e x₁ x₂ : Fin (2 * (n - 1))),
      ((x₁ = cyclicPred h2n' e ∧ x₂ = e) ∨ (x₁ = e ∧ x₂ = cyclicPred h2n' e)) →
      ∀ c₁ c₂ : Fin (2 * n), IntervalsCross (σ (restackSecOf hn2 e x₁))
        (σ (restackSecOf hn2 e x₂)) c₁ c₂ →
      IntervalsCross (σ (cyclicPred (by omega) (crimpKeepIdx hn2 e)))
        (σ (crimpKeepIdx hn2 e)) c₁ c₂ := fun e x₁ x₂ hp c₁ c₂ hc ↦ by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [restackSecOf_pred, restackSecOf_self] at hc
    · rw [restackSecOf_self, restackSecOf_pred, intervalsCross_comm_left] at hc; exact hc
  have hkill : σ (restackSecOf hn2 e₁ a₁) < σ (restackSecOf hn2 e₂ d₁) →
      σ (restackSecOf hn2 e₂ d₁) < σ (restackSecOf hn2 e₁ a₂) →
      σ (restackSecOf hn2 e₁ a₂) < σ (restackSecOf hn2 e₂ d₂) → False :=
    fun h1 h2 h3 ↦ hσ.no_crossing hev hpe <| intervalsCross_symm <|
      hsec_pair e₂ d₁ d₂ hd_pair _ _ <| intervalsCross_symm <|
        hsec_pair e₁ a₁ a₂ ha_pair _ _ <| by
          rw [intervalsCross_iff, min_eq_left (le_of_lt hσ_a), max_eq_right (le_of_lt hσ_a),
            min_eq_left (le_of_lt hσ_d), max_eq_right (le_of_lt hσ_d)]
          exact Or.inl ⟨h1, h2, h3⟩
  by_cases hno1 : restackBucket hn2 α σ a₁ ≠ 1 ∧ restackBucket hn2 α σ d₁ ≠ 1 ∧
      restackBucket hn2 α σ a₂ ≠ 1 ∧ restackBucket hn2 α σ d₂ ≠ 1
  · exact restack_no_crossing_no_one hn2 hpos hK hmin hf1 hf2 hσ hev hpe ha_pair hd_pair
      hcr1 hcr2 hcr3 hkill hno1
  · exact restack_no_crossing_some_one hn2 hpos hK hmin hf1 hf2 hσ he12_ne hev hpe ha_pair hd_pair
      hcr1 hcr2 hcr3 hkill (by tauto)

private lemma restack_crimpAtOne_valley {n : ℕ} (hn2 : 2 ≤ n) {α : Fin (2 * n) → R}
    {f : MVAssignment (Fin (2 * n))} {σ : Equiv.Perm (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hf1 : f ⟨1, by omega⟩ = .valley) (hf2 : f ⟨2, by omega⟩ = .mountain)
    (hσ : IsFlatVertexLayering (by omega) α f σ) :
    IsFoldableFlatVertex (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f) := by
  refine ⟨permOfInjectiveKey (restackKey hn2 α σ) (restackKey_injective hn2 α σ),
    fun c ↦ ?_, fun c w hp ↦ ?_, fun c d heven hp ↦ ?_⟩
  · rw [permOfInjectiveKey_lt_iff, restackKey_crease_lt_iff hn2 hpos hK hmin hf1 hf2 hσ,
      crimpMVAtOne_apply, ← crimpKeepIdx_neg_one_pow hn2 c, hσ.sign_iff]
  · rw [permOfInjectiveKey_between_iff]
    exact restack_no_piercing hn2 hpos hK hmin hf1 hf2 hσ c w hp
  · rw [permOfInjectiveKey_intervalsCross_iff]
    rw [foldedCreasePos_crimpAnglesAtOne, foldedCreasePos_crimpAnglesAtOne] at hp
    intro hcross
    have heven_k : Even ((crimpKeepIdx hn2 c : ℕ) + (crimpKeepIdx hn2 d : ℕ)) := by
      rwa [Nat.even_add, crimpKeepIdx_even_iff, crimpKeepIdx_even_iff, ← Nat.even_add]
    rw [intervalsCross_iff] at hcross
    rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact restack_no_crossing_ordered hn2 hpos hK hmin hf1 hf2 hσ heven_k hp h1 h2 h3
    · exact restack_no_crossing_ordered hn2 hpos hK hmin hf1 hf2 hσ
        (by rwa [add_comm]) hp.symm h1 h2 h3

/-- Backward crimp reduction at sector `1`: if sector `1` is a weak local minimum with opposite
bounding crease signs and `(α, f)` is flat-foldable under Kawasaki--Justin, then the crimped
vertex `(crimpAnglesAtOne hn2 α, crimpMVAtOne hn2 f)` is flat-foldable. -/
theorem isFoldableFlatVertex_to_crimpAtOne {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hne : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩)
    (hfold : IsFoldableFlatVertex (by omega) α f) :
    IsFoldableFlatVertex (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f) := by
  cases hf1 : f ⟨1, by omega⟩ <;> cases hf2 : f ⟨2, by omega⟩
  · exact absurd (hf1.trans hf2.symm) hne
  · rw [← isFoldableFlatVertex_flip_iff, ← crimpMVAtOne_flip]
    rcases (isFoldableFlatVertex_flip_iff (by omega) α f).mpr hfold with ⟨σ, hσ⟩
    exact restack_crimpAtOne_valley hn2 hpos hK hmin (by simp [hf1]) (by simp [hf2]) hσ
  · rcases hfold with ⟨σ, hσ⟩
    exact restack_crimpAtOne_valley hn2 hpos hK hmin hf1 hf2 hσ
  · exact absurd (hf1.trans hf2.symm) hne

/-- Exact crimp equivalence at sector `1`: if sector `1` is a weak local minimum and creases `1`
and `2` have opposite signs, `f` is flat-foldable on `α` if and only if `crimpMVAtOne hn2 f` is
flat-foldable on `crimpAnglesAtOne hn2 α`. -/
theorem isFoldableFlatVertex_iff_crimpAtOne {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α ⟨1, by omega⟩)
    (hne : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩) :
    IsFoldableFlatVertex (by omega) α f ↔
      IsFoldableFlatVertex (by omega) (crimpAnglesAtOne hn2 α) (crimpMVAtOne hn2 f) :=
  ⟨isFoldableFlatVertex_to_crimpAtOne hn2 hpos hK hmin hne,
    isFoldableFlatVertex_of_crimpAtOne hn2 hpos hmin hne⟩

/-- Exact crimp equivalence at any weak local minimum sector `i`: when `f i ≠ f (cyclicSucc i)`,
`f` is flat-foldable on `α` if and only if `crimpMV hn2 i f` is flat-foldable on
`crimpAngles hn2 i α`. -/
theorem isFoldableFlatVertex_iff_crimp {n : ℕ} (hn2 : 2 ≤ n) {i : Fin (2 * n)}
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hmin : IsWeakLocalMin (by omega) α i)
    (hne : f i ≠ f (cyclicSucc (by omega) i)) :
    IsFoldableFlatVertex (by omega) α f ↔
      IsFoldableFlatVertex (by omega) (crimpAngles hn2 i α) (crimpMV hn2 i f) := by
  obtain ⟨_, h1, h2⟩ := shiftToOne_indices hn2 i
  have hne' : shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f ⟨1, by omega⟩ ≠
      shiftMV (by omega) ((i.val + 2 * n - 1) % (2 * n)) f ⟨2, by omega⟩ := by
    rw [shiftMV_apply, shiftMV_apply, h1, h2]; exact hne
  rw [← isFoldableFlatVertex_shift_iff (by omega) ((i.val + 2 * n - 1) % (2 * n)) hK f]
  exact isFoldableFlatVertex_iff_crimpAtOne hn2 (isPositiveAngleSeq_shiftAngles (by omega) _ hpos)
    (satisfiesKawasaki_shiftAngles (by omega) _ hK) (isWeakLocalMin_one_shiftAngles hn2 hmin) hne'

end CrimpRestack

end OrigamiFlatFold
