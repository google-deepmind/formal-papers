module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuFullStab

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Pure-Pure and Pure-Mixed Orbit Coverings for Sudoku Enumeration

This module proves the Pure-Pure orbit decomposition (`Matrix.sum_purePure_orbits`, 5 orbits of
280 partitions), the general canonical-minimum orbit covering theorem
(`Matrix.sum_eq_of_orbit_cover`), and the Pure-Mixed orbit decomposition
(`Matrix.sum_pureMixed_orbits`, 10 `Stab(0)`-orbits of 2,520 unordered mixed triples).

## Main declarations

* `Matrix.sum_purePure_orbits`
* `Matrix.sum_eq_of_orbit_cover`
* `Matrix.sum_pureMixed_orbits`
-/

@[expose] public section

namespace Matrix

section PurePureCovering

private def ppWitTable : ℕ := packWords 273 [
  0x0d0e8a6420619d14c840c3b229908168754321030cea8642061d950c840c3b2a19080,
  0x0d0ea86420a19d50c84143b2a1908221087654330ec86a420619d0d4840b43a1a9081,
  0x04210cea865da150c841bc32a190838765432106d0e8a6420a19d14c84143b2299082,
  0x10eca68420da1d0d4841433a1a90828764352104d0ea68420a19d4d084143b29a1082,
  0x10ec68a4209a1cd508414339aa10828763542104420d0ea865da14d0841bc329a1083,
  0x0a86f0c420d50e1d8841bb41aa108378635421070ec6a8420da1cd148414339a29082,
  0x08a6d0e420950da1c841229c3390825438672104a86ed0420d14e1d88412a1c3b1082,
  0x0a690ce42094d1da0841a1ac3b10825348762104a68f0c420d4d21d8841c3b1082a19,
  0x06a90ec4208d51e188419aa43b1083867210543286ad0e42094d1a1c84121ac339082,
  0x0d0e420a864d15a1c8411aa343908234586721046a90ce4208d51da08419a2c3b1082,
  0x0d0e8a6240a19d14c48143b229890268754312050cea86240a1d950c48110843b2299,
  0x0d0ea68240a19d4d048143b29a09022108674532ed0a86240de1950c481c3b2a18903,
  0x0420d0e8a65da14d0481bc329a09038765341206d0e86a240a19d0d448143b21a8902,
  0x10ec6a8240da1cd144814339a289028763451204d0e6a8240a19cd5048143b1aa0902,
  0x0a86ed0240d14e1d84812a1c3b09025437861206a870ec240dda0d50481bc31aa0903,
  0x0a68f0c240d4d21d8481c3b10822994536871204a86d0e240914e19c4812a1c338902,
  0x086ad0e24094d1a1c48121ac3389025348671204a68ed0240d0d61d848129a43b0902,
  0x06a90ce2408d51da04819a2c3b090235487612046a8f0c240cd521d8481c339082299,
  0x0a690ec204d50e1d8409908343a1a9687210453268ad0e2408d51a1c4811a2c338902,
  0x10ec4208a6a19c84114d343908229a68721054350ce420a86a1d884150d1aa43b0813,
  0x0d0e240a86a19c48150d43b0902a1a3547861026a68f0c204d50de18409908433a1a9,
  0x06a90ec20494d21d840943b1aa081287653410250ec2408a6a19c48114d343890229a,
  0x10cea68204a1d8408d513c322990848764532108f0ca8642121d950c84243b08129a2,
  0x10ce8a64211da150c842433aa19084867102534468b0ec204950e1d84094339aa0812,
  0x0d0e204a6890d61d8409229c3b08126873541024d0ea68204a19c408d513b42299084,
  0x0a86ed0204c8421d90d4b438811aa26784532108d0e8a642119e150c842343aa19084,
  0x10ce2048a69a1c40914d3438812a1a86710254350ec204a868d51da0409a9a3b40813,
  0x10eca6842121d84814d11aa433881253486710250ec68a204a1d950c40943b081229a,
  0x0a870ce204a19cd14409433aa188128761203544f0c86a42121d90d48423c329a1084,
  0x10ce2406a89da10d4842433a1a908476853421090cea68421219c4814d11a2c338812,
  0x0cf0a684211a1d4d084234389029a243586710248a70ce2049a1cd14409343aa18812,
  0x06a8d0e20494d1a1c40943b21a88128764531024d0e2406a899e10d4842343a1a9084,
  0x10ce8a6204a1d8840d513c31a290848763452108f0c6a842121d8d5084243b10829a2,
  0x10ce68a4211da0d508424339aa1084867210534468ad0e204950da1c409433a1a8812,
  0x0d0e420a6890d5a1c409229b4388126874351024d0e8a6204a19c840d513b41a29084,
  0x10eca68204e1d950c409b439081aa26783452108d0e68a42119e0d508423439aa1084,
  0x0d0e24068a9a1c4090d53438811a2a6871204354d0e42086a9a1c8410d4c3b1aa0813,
  0x10ce24086aa19c8410d543390821a97863541026f0ca68204de1950c409b439081a2a,
  0x0ed06a8204dda14d0409bb42a1881386721034550ce24068aa19c4090d54338811a2a,
  0x10ec42068aa1d8480d1543b08121aa87610234550ec24086aa1d88410d543b10821a9]

private def ppCls (p : ℕ) : ℕ := (ppWitTable >>> (39 * p)) % 8

private def ppCode (p : ℕ) : ℕ := (ppWitTable >>> (39 * p + 3)) % 68719476736

private def ppRepNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 11
  | 3 => 17
  | _ => 155

private def ppRep : Fin 5 → Fin 280
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 17
  | ⟨4, _⟩ => 155

private lemma ppRepNat_eq (c : Fin 5) : ppRepNat c.val = (ppRep c).val := by
  fin_cases c <;> rfl

private lemma ppWit_ok :
    checkPow2 (fun p ↦ if Nat.ble 280 p then true else
      Nat.blt (ppCls p) 5 && validPerm9Code (ppCode p) &&
      Nat.beq (actPartFast (ppCode p) 0) 0 &&
      Nat.beq (actPartFast (ppCode p) (ppRepNat (ppCls p))) p) 9 0 = true := rfl

private def ppCnt (c : ℕ) : ℕ :=
  sumPow2 (fun p ↦ if Nat.ble 280 p then 0 else if Nat.beq (ppCls p) c then 1 else 0) 9 0

private lemma ppCnt_0 : ppCnt 0 = 1 := rfl

private lemma ppCnt_1 : ppCnt 1 = 27 := rfl

private lemma ppCnt_2 : ppCnt 2 = 162 := rfl

private lemma ppCnt_3 : ppCnt 3 = 54 := rfl

private lemma ppCnt_4 : ppCnt 4 = 36 := rfl

/-- Pure-Pure sum reduction: all 280 partitions collapse into 5 `Stab(0)`-orbits with sizes
`1, 27, 162, 54, 36`. -/
theorem sum_purePure_orbits :
    (∑ p : Fin 280, innerSum (0, 0, 0) (p, p, p)) =
      1 * innerSum (0, 0, 0) (0, 0, 0) +
      27 * innerSum (0, 0, 0) (1, 1, 1) +
      162 * innerSum (0, 0, 0) (11, 11, 11) +
      54 * innerSum (0, 0, 0) (17, 17, 17) +
      36 * innerSum (0, 0, 0) (155, 155, 155) := by
  have hspec : ∀ p : Fin 280,
      ppCls p.val < 5 ∧ validPerm9Code (ppCode p.val) = true ∧
      actPartFast (ppCode p.val) 0 = 0 ∧
      actPartFast (ppCode p.val) (ppRepNat (ppCls p.val)) = p.val := fun p ↦ by
    have hp := forall_of_checkPow2 ppWit_ok p.val (Nat.zero_le _)
      (Nat.lt_of_lt_of_le p.isLt (by decide))
    have hble : Nat.ble 280 p.val = false := by
      simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
      Nat.beq_eq] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩
  let cls : Fin 280 → Fin 5 := fun p ↦ ⟨ppCls p.val, (hspec p).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := cls) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ c : Fin 5,
      (∑ p ∈ Finset.univ.filter (fun x : Fin 280 ↦ cls x = c), innerSum (0, 0, 0) (p, p, p)) =
        ppCnt c.val * innerSum (0, 0, 0) (ppRep c, ppRep c, ppRep c) := fun c ↦ by
    have hconst : ∀ p ∈ Finset.univ.filter (fun x : Fin 280 ↦ cls x = c),
        innerSum (0, 0, 0) (p, p, p) = innerSum (0, 0, 0) (ppRep c, ppRep c, ppRep c) := by
      intro p hp
      have hcl : cls p = c := (Finset.mem_filter.mp hp).2
      have hclv : ppCls p.val = c.val := congrArg Fin.val hcl
      obtain ⟨_, hv, h0, hrep⟩ := hspec p
      rw [hclv, ppRepNat_eq c] at hrep
      have ha0 : actPart (perm9OfCode (ppCode p.val)) 0 = 0 :=
        actPart_perm9OfCode_eq hv h0
      have har : actPart (perm9OfCode (ppCode p.val)) (ppRep c) = p :=
        actPart_perm9OfCode_eq hv hrep
      have hin := innerSum_actPart (perm9OfCode (ppCode p.val)) (0, 0, 0)
        (ppRep c, ppRep c, ppRep c)
      rw [ha0, har] at hin
      exact hin
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    refine congrArg (· * innerSum (0, 0, 0) (ppRep c, ppRep c, ppRep c)) ?_
    rw [Finset.card_filter, sum_fin_eq_sumPow2 (N := 280) (d := 9) _ (by decide)]
    unfold ppCnt
    refine congrArg (fun f ↦ sumPow2 f 9 0) (funext fun p ↦ ?_)
    by_cases hp : p < 280
    · have hble : Nat.ble 280 p = false := by
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      simp only [hp, dite_true, hble, Bool.false_eq_true, ↓reduceIte, cls, Fin.ext_iff,
        Nat.beq_eq]
    · have hble : Nat.ble 280 p = true := by simp only [Nat.ble_eq]; omega
      simp only [hp, dite_false, hble, ↓reduceIte]
  have h5 : ∀ F : Fin 280 → ℕ,
      (∑ c : Fin 5, ppCnt c.val * F (ppRep c)) =
        1 * F 0 + 27 * F 1 + 162 * F 11 + 54 * F 17 + 36 * F 155 := fun F ↦ by
    rw [Fin.sum_univ_five]
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    have hr0 : ppRep 0 = 0 := rfl
    have hr1 : ppRep 1 = 1 := rfl
    have hr2 : ppRep 2 = 11 := rfl
    have hr3 : ppRep 3 = 17 := rfl
    have hr4 : ppRep 4 = 155 := rfl
    rw [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, ppCnt_0, ppCnt_1, ppCnt_2,
      ppCnt_3, ppCnt_4, hr0, hr1, hr2, hr3, hr4]
  rw [Finset.sum_congr rfl fun c _ ↦ hfib c]
  exact h5 fun p ↦ innerSum (0, 0, 0) (p, p, p)

end PurePureCovering

section OrbitMinCover

private def triKey (a b c : ℕ) : ℕ := 78400 * a + 280 * b + c

private def finTriKey (s : Fin 280 × Fin 280 × Fin 280) : ℕ :=
  triKey s.1.val s.2.1.val s.2.2.val

private lemma disjoint_orbit_of_min {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (act : G → α → α) (key : α → ℕ)
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    {x y : α} (hx : ∀ g : G, key x ≤ key (act g x)) (hy : ∀ g : G, key y ≤ key (act g y))
    (hne : key x ≠ key y) :
    Disjoint (Finset.univ.image fun g : G ↦ act g x)
      (Finset.univ.image fun g : G ↦ act g y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rcases Finset.mem_image.mp hzx with ⟨g₁, _, rfl⟩
  rcases Finset.mem_image.mp hzy with ⟨g₂, _, h2⟩
  have hxy : act (g₁⁻¹ * g₂) y = x := by
    rw [hmul, h2, ← hmul, inv_mul_cancel, hone]
  have hyx : act (g₂⁻¹ * g₁) x = y := by
    rw [hmul, ← h2, ← hmul, inv_mul_cancel, hone]
  have hle1 : key y ≤ key x := hxy ▸ hy (g₁⁻¹ * g₂)
  have hle2 : key x ≤ key y := hyx ▸ hx (g₂⁻¹ * g₁)
  exact hne (le_antisymm hle2 hle1)

private def orbsUnion {G α : Type*} [Fintype G] [DecidableEq α] (act : G → α → α) :
    List (α × ℕ) → Finset α
  | [] => ∅
  | p :: rest => (Finset.univ.image fun g : G ↦ act g p.1) ∪ orbsUnion act rest

private lemma mem_orbsUnion_iff {G α : Type*} [Fintype G] [DecidableEq α] (act : G → α → α)
    (L : List (α × ℕ)) (z : α) :
    z ∈ orbsUnion act L ↔ ∃ p ∈ L, z ∈ Finset.univ.image fun g : G ↦ act g p.1 := by
  induction L with
  | nil => simp [orbsUnion]
  | cons p rest ih => simp [orbsUnion, ih]

private lemma orbsUnion_spec {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (act : G → α → α) (key : α → ℕ) (Target : Finset α) (F : α → ℕ)
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hclosed : ∀ g x, x ∈ Target → act g x ∈ Target)
    (hinv : ∀ g x, F (act g x) = F x)
    (L : List (α × ℕ))
    (hnd : (L.map fun p ↦ key p.1).Nodup)
    (hgood : ∀ p ∈ L, p.1 ∈ Target ∧ (∀ g : G, key p.1 ≤ key (act g p.1)) ∧
      (Finset.univ.image fun g : G ↦ act g p.1).card = p.2) :
    orbsUnion act L ⊆ Target ∧
      (orbsUnion act L).card = (L.map Prod.snd).sum ∧
      (∑ x ∈ orbsUnion act L, F x) = (L.map fun p ↦ p.2 * F p.1).sum := by
  induction L with
  | nil => simp [orbsUnion]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    have hp := hgood p (List.mem_cons_self ..)
    have hrest := ih hnd.2 (fun q hq ↦ hgood q (List.mem_cons_of_mem _ hq))
    have hsubp : (Finset.univ.image fun g : G ↦ act g p.1) ⊆ Target := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
      exact hclosed g p.1 hp.1
    have hdisj : Disjoint (Finset.univ.image fun g : G ↦ act g p.1) (orbsUnion act rest) := by
      rw [Finset.disjoint_left]
      intro z hzp hzr
      rcases (mem_orbsUnion_iff act rest z).mp hzr with ⟨q, hq, hzq⟩
      have hqg := hgood q (List.mem_cons_of_mem _ hq)
      have hne : key p.1 ≠ key q.1 := fun heq ↦ hnd.1 q hq heq.symm
      exact Finset.disjoint_left.mp
        (disjoint_orbit_of_min act key hone hmul hp.2.1 hqg.2.1 hne) hzp hzq
    refine ⟨Finset.union_subset hsubp hrest.1, ?_, ?_⟩
    · rw [orbsUnion, Finset.card_union_of_disjoint hdisj, hp.2.2, hrest.2.1,
        List.map_cons, List.sum_cons]
    · rw [orbsUnion, Finset.sum_union hdisj, sum_orbit_of_invariant act F hinv p.1, hp.2.2,
        hrest.2.2, List.map_cons, List.sum_cons]

/-- Canonical-minimum orbit covering identity: if a list of orbit representatives has pairwise
distinct keys, each representative minimizes `key` on its orbit, and the orbit sizes sum to
`Target.card`, then summing a `G`-invariant function over `Target` equals the orbit-weighted sum
over the list. -/
theorem sum_eq_of_orbit_cover {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (act : G → α → α) (key : α → ℕ) (Target : Finset α) (F : α → ℕ)
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hclosed : ∀ g x, x ∈ Target → act g x ∈ Target)
    (hinv : ∀ g x, F (act g x) = F x)
    (L : List (α × ℕ))
    (hnd : (L.map fun p ↦ key p.1).Nodup)
    (hgood : ∀ p ∈ L, p.1 ∈ Target ∧ (∀ g : G, key p.1 ≤ key (act g p.1)) ∧
      (Finset.univ.image fun g : G ↦ act g p.1).card = p.2)
    (hsum : (L.map Prod.snd).sum = Target.card) :
    (∑ x ∈ Target, F x) = (L.map fun p ↦ p.2 * F p.1).sum := by
  obtain ⟨hsub, hcard, hval⟩ := orbsUnion_spec act key Target F hone hmul hclosed hinv L hnd hgood
  have heq : orbsUnion act L = Target :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq, hval]

private def strictSortedKeys : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (a1, x1, y1, _, _) :: (a2, x2, y2, t2, s2) :: rest =>
      Nat.blt (triKey a1 x1 y1) (triKey a2 x2 y2) &&
        strictSortedKeys ((a2, x2, y2, t2, s2) :: rest)

private lemma strictSortedKeys_nodup :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ), strictSortedKeys L = true →
      (L.map fun p ↦ triKey p.1 p.2.1 p.2.2.1).Nodup := by
  have hpw : ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ), strictSortedKeys L = true →
      (L.map fun p ↦ triKey p.1 p.2.1 p.2.2.1).Pairwise (· < ·) := by
    intro L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons p rest ih =>
      cases rest with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons q rest2 =>
        rcases p with ⟨a1, x1, y1, t1, s1⟩
        rcases q with ⟨a2, x2, y2, t2, s2⟩
        intro h
        simp only [strictSortedKeys, Bool.and_eq_true, Nat.blt_eq] at h
        have hih := ih h.2
        simp only [List.map_cons, List.pairwise_cons] at hih ⊢
        refine ⟨?_, hih⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact h.1
        · exact lt_trans h.1 (hih.1 k hk')
  intro L h
  exact (hpw L h).imp ne_of_lt


private def combBS (p q : Bool × ℕ) : Bool × ℕ :=
  (p.1 && q.1, p.2 + q.2)

private def foldFin6 (f : Fin 6 → Bool × ℕ) : Bool × ℕ :=
  combBS (combBS (f 0) (f 1)) (combBS (combBS (f 2) (f 3)) (combBS (f 4) (f 5)))


private lemma foldFin6_spec (f : Fin 6 → Bool × ℕ) :
    ((foldFin6 f).1 = true ↔ ∀ i : Fin 6, (f i).1 = true) ∧
      (foldFin6 f).2 = ∑ i : Fin 6, (f i).2 := by
  constructor
  · simp only [foldFin6, combBS, Bool.and_eq_true]
    constructor
    · intro h i; fin_cases i
      · exact h.1.1
      · exact h.1.2
      · exact h.2.1.1
      · exact h.2.1.2
      · exact h.2.2.1
      · exact h.2.2.2
    · intro h; exact ⟨⟨h 0, h 1⟩, ⟨⟨h 2, h 3⟩, ⟨h 4, h 5⟩⟩⟩
  · simp only [foldFin6, combBS, Fin.sum_univ_six]; omega


private def mkTriFin (a x y : ℕ) : Fin 280 × Fin 280 × Fin 280 :=
  (Fin.ofNat 280 a, Fin.ofNat 280 x, Fin.ofNat 280 y)

private lemma mkTriFin_vals {a x y : ℕ} (ha : a < 280) (hx : x < 280) (hy : y < 280) :
    (mkTriFin a x y).1.val = a ∧ (mkTriFin a x y).2.1.val = x ∧
      (mkTriFin a x y).2.2.val = y := by
  simp only [mkTriFin, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, and_self]

private lemma mkTriFin_mem_mixed {a x y t : ℕ} (ha : a < 280) (hx : x < 280) (hy : y < 280)
    (ht : t < 54) (hmx : actPartFast (permOfIdxCode a) (mix0P1 t) = x)
    (hmy : actPartFast (permOfIdxCode a) (mix0P2 t) = y) :
    mkTriFin a x y ∈ mixedOrderedFinset := by
  have hrv := mkTriFin_vals ha hx hy
  rw [mem_mixedOrderedFinset_iff, stackMult_eq_six_iff]
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · rw [permOfIdx_eq_perm9OfCode]
    exact (actPart_perm9OfCode_eq (validPerm9Code_permOfIdxCode (mkTriFin a x y).1)
      (by simpa [hrv.1, hrv.2.1, mix0Pair_fst_val] using hmx)).symm
  · rw [permOfIdx_eq_perm9OfCode]
    exact (actPart_perm9OfCode_eq (validPerm9Code_permOfIdxCode (mkTriFin a x y).1)
      (by simpa [hrv.1, hrv.2.2, mix0Pair_snd_val] using hmy)).symm

end OrbitMinCover

section PureMixedCovering

private lemma sortTriple_mem_triTree_of_mem_mixed {s : Fin 280 × Fin 280 × Fin 280}
    (hs : s ∈ mixedOrderedFinset) : sortTriple s ∈ triTree.triples.toFinset := by
  let F : Fin 280 × Fin 280 × Fin 280 → ℕ :=
    fun t ↦ if sortTriple t ∈ triTree.triples.toFinset then 0 else 1
  have hsum := sum_mixedOrdered_eq_triTree F
  rw [sum_mixStack_eq_sum_mixedOrdered] at hsum
  have hzero : ∀ t ∈ triTree.triples,
      F (t.1, t.2.1, t.2.2) + F (t.1, t.2.2, t.2.1) +
      F (t.2.1, t.1, t.2.2) + F (t.2.1, t.2.2, t.1) +
      F (t.2.2, t.1, t.2.1) + F (t.2.2, t.2.1, t.1) = 0 := by
    intro t ht
    have hlt := triTree_sorted_spec.2.1 t ht
    have hst : sortTriple t = t := sortTriple_of_lt hlt.1 hlt.2
    have hmem : t ∈ triTree.triples.toFinset := List.mem_toFinset.mpr ht
    have hp : ∀ i : Fin 6, F (permTripleIdx i t) = 0 := fun i ↦ by
      simp only [F, ← permTriple_s3Perm, sortTriple_permTriple, hst, hmem, ↓reduceIte]
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
    simp only [permTripleIdx_0, permTripleIdx_1, permTripleIdx_2, permTripleIdx_3,
      permTripleIdx_4, permTripleIdx_5] at h0 h1 h2 h3 h4 h5
    omega
  have hrhs : (∑ t ∈ mixedOrderedFinset, F t) = 0 := by
    rw [hsum, List.map_congr_left hzero, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero]
  have hFs : F s = 0 := (Finset.sum_eq_zero_iff.mp hrhs) s hs
  by_contra hnot
  simp only [F, hnot, ↓reduceIte] at hFs
  exact absurd hFs (by decide)

private abbrev Tri2520 := {s : Fin 280 × Fin 280 × Fin 280 // s ∈ triTree.triples.toFinset}

private def pmAct (g : Stab0) (s : Tri2520) : Tri2520 :=
  ⟨sortTriple (actTriple g.val s.val), by
    apply sortTriple_mem_triTree_of_mem_mixed
    rw [mem_mixedOrderedFinset_iff, actTriple_def, stackMult_actPart]
    exact triTree_all_mix s.val (List.mem_toFinset.mp s.property)⟩

private lemma pmAct_val (g : Stab0) (s : Tri2520) :
    (pmAct g s).val = sortTriple (actTriple g.val s.val) := rfl

private lemma pmAct_one (s : Tri2520) : pmAct 1 s = s := by
  apply Subtype.ext
  have hlt := triTree_sorted_spec.2.1 s.val (List.mem_toFinset.mp s.property)
  rw [pmAct_val, OneMemClass.coe_one, actTriple_one, sortTriple_of_lt hlt.1 hlt.2]

private lemma pmAct_mul (g₁ g₂ : Stab0) (s : Tri2520) :
    pmAct (g₁ * g₂) s = pmAct g₁ (pmAct g₂ s) := by
  apply Subtype.ext
  rw [pmAct_val, pmAct_val, pmAct_val, Subgroup.coe_mul]
  exact sortTriple_actTriple_mul g₁.val g₂.val s.val

private lemma innerSum_pmAct (g : Stab0) (s : Tri2520) :
    innerSum (0, 0, 0) (pmAct g s).val = innerSum (0, 0, 0) s.val := by
  rw [pmAct_val, innerSum_zero_sortTriple]
  have h0 : actTriple g.val (0, 0, 0) = (0, 0, 0) := by
    have hg := mem_stab0_iff.mp g.property
    simp [actTriple_def, hg]
  conv_lhs => rw [← h0]
  exact innerSum_actTriple g.val (0, 0, 0) s.val

private def scanPM (a x y : ℕ) : Bool × ℕ :=
  let k0 := triKey a x y
  foldFin6 fun i1 ↦ foldFin6 fun i2 ↦ foldFin6 fun i3 ↦ foldFin6 fun i4 ↦
    let r := sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
      (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)
    (Nat.ble k0 (triKey r.1 r.2.1 r.2.2),
      if Nat.beq r.1 a && Nat.beq r.2.1 x && Nat.beq r.2.2 y then 1 else 0)

private def checkPMItem (item : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, x, y, t, sz) := item
  let gc := permOfIdxCode a
  let sc := scanPM a x y
  Nat.blt a x && Nat.blt x y && Nat.blt y 280 && Nat.blt t 54 &&
    Nat.beq (actPartFast gc (mix0P1 t)) x &&
    Nat.beq (actPartFast gc (mix0P2 t)) y &&
    sc.1 && Nat.beq (sc.2 * sz) 1296

private lemma checkPMItem_sound {item : ℕ × ℕ × ℕ × ℕ × ℕ} (hok : checkPMItem item = true) :
    ∃ (hs : mkTriFin item.1 item.2.1 item.2.2.1 ∈ triTree.triples.toFinset),
      finTriKey (mkTriFin item.1 item.2.1 item.2.2.1) = triKey item.1 item.2.1 item.2.2.1 ∧
      (∀ g : Stab0,
        finTriKey (mkTriFin item.1 item.2.1 item.2.2.1) ≤
          finTriKey (pmAct g ⟨mkTriFin item.1 item.2.1 item.2.2.1, hs⟩).val) ∧
      (Finset.univ.image fun g : Stab0 ↦
        pmAct g ⟨mkTriFin item.1 item.2.1 item.2.2.1, hs⟩).card = item.2.2.2.2 := by
  rcases item with ⟨a, x, y, t, sz⟩
  simp only [checkPMItem, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hax, hxy⟩, hy280⟩, ht54⟩, hmx⟩, hmy⟩, hge⟩, hsz⟩ := hok
  have ha280 : a < 280 := by omega
  have hx280 : x < 280 := by omega
  let rep := mkTriFin a x y
  have hrv : rep.1.val = a ∧ rep.2.1.val = x ∧ rep.2.2.val = y :=
    mkTriFin_vals ha280 hx280 hy280
  have hmix : rep ∈ mixedOrderedFinset := mkTriFin_mem_mixed ha280 hx280 hy280 ht54 hmx hmy
  have hmem : rep ∈ triTree.triples.toFinset := by
    have hs := sortTriple_mem_triTree_of_mem_mixed hmix
    have hlt1 : rep.1 < rep.2.1 := by rw [Fin.lt_def, hrv.1, hrv.2.1]; exact hax
    have hlt2 : rep.2.1 < rep.2.2 := by rw [Fin.lt_def, hrv.2.1, hrv.2.2]; exact hxy
    rwa [sortTriple_of_lt hlt1 hlt2] at hs
  have hkey : finTriKey rep = triKey a x y := by simp only [finTriKey, hrv.1, hrv.2.1, hrv.2.2]
  have hactVal : ∀ i : Fin 6 × Fin 6 × Fin 6 × Fin 6,
      let r := (pmAct (stab0OfIdx i) ⟨rep, hmem⟩).val
      let s := sortTripleNat (actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 a)
        (actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 x)
        (actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 y)
      r.1.val = s.1 ∧ r.2.1.val = s.2.1 ∧ r.2.2.val = s.2.2 := fun i ↦ by
    have h0 :
        ((pmAct (stab0OfIdx i) ⟨rep, hmem⟩).val.1.val,
         (pmAct (stab0OfIdx i) ⟨rep, hmem⟩).val.2.1.val,
         (pmAct (stab0OfIdx i) ⟨rep, hmem⟩).val.2.2.val) =
        sortTripleNat (actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 a)
          (actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 x)
          (actStab0Fast i.1 i.2.1 i.2.2.1 i.2.2.2 y) := by
      rw [pmAct_val, sortTriple_val, actTriple_def, actStab0Fast_eq, actStab0Fast_eq,
        actStab0Fast_eq, hrv.1, hrv.2.1, hrv.2.2]
    have hproj : ∀ {u v w : ℕ} {t : ℕ × ℕ × ℕ},
        (u, v, w) = t → u = t.1 ∧ v = t.2.1 ∧ w = t.2.2 := by
      rintro u v w ⟨t1, t2, t3⟩ h
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    exact hproj h0
  have hall : ∀ i : Fin 6 × Fin 6 × Fin 6 × Fin 6,
      triKey a x y ≤ finTriKey (pmAct (stab0OfIdx i) ⟨rep, hmem⟩).val := fun ⟨i1, i2, i3, i4⟩ ↦ by
    dsimp only [scanPM] at hge
    have h1 := ((foldFin6_spec _).1.mp hge) i1
    have h2 := ((foldFin6_spec _).1.mp h1) i2
    have h3 := ((foldFin6_spec _).1.mp h2) i3
    have h4 := ((foldFin6_spec _).1.mp h3) i4
    simp only [Nat.ble_eq] at h4
    obtain ⟨hv1, hv2, hv3⟩ := hactVal (i1, i2, i3, i4)
    simp only [finTriKey, hv1, hv2, hv3]
    exact h4
  have hmin : ∀ g : Stab0, finTriKey rep ≤ finTriKey (pmAct g ⟨rep, hmem⟩).val := fun g ↦ by
    obtain ⟨i, rfl⟩ := stab0OfIdx_bijective.2 g
    rw [hkey]; exact hall i
  have hcnt : (scanPM a x y).2 =
      (Finset.univ.filter fun g : Stab0 ↦ pmAct g ⟨rep, hmem⟩ = ⟨rep, hmem⟩).card := by
    rw [Finset.card_filter]
    have hsc : (scanPM a x y).2 = ∑ i1 : Fin 6, ∑ i2 : Fin 6, ∑ i3 : Fin 6, ∑ i4 : Fin 6,
        (if pmAct (stab0OfIdx (i1, i2, i3, i4)) ⟨rep, hmem⟩ = ⟨rep, hmem⟩ then 1 else 0) := by
      have hf6 := fun f ↦ (foldFin6_spec f).2
      simp only [scanPM, hf6]
      refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun i2 _ ↦
        Finset.sum_congr rfl fun i3 _ ↦ Finset.sum_congr rfl fun i4 _ ↦ ?_
      obtain ⟨hv1, hv2, hv3⟩ := hactVal (i1, i2, i3, i4)
      have hiff : (Nat.beq (sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
            (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)).1 a &&
          Nat.beq (sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
            (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)).2.1 x &&
          Nat.beq (sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
            (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)).2.2 y) = true ↔
          pmAct (stab0OfIdx (i1, i2, i3, i4)) ⟨rep, hmem⟩ = ⟨rep, hmem⟩ := by
        simp only [Bool.and_eq_true, Nat.beq_eq, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff,
          hrv.1, hrv.2.1, hrv.2.2, ← hv1, ← hv2, ← hv3, and_assoc]
      by_cases h : pmAct (stab0OfIdx (i1, i2, i3, i4)) ⟨rep, hmem⟩ = ⟨rep, hmem⟩
      · simp [hiff.mpr h, h]
      · have hf : ¬ ((Nat.beq (sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
            (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)).1 a &&
          Nat.beq (sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
            (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)).2.1 x &&
          Nat.beq (sortTripleNat (actStab0Fast i1 i2 i3 i4 a)
            (actStab0Fast i1 i2 i3 i4 x) (actStab0Fast i1 i2 i3 i4 y)).2.2 y) = true) :=
          fun ht ↦ h (hiff.mp ht)
        simp [hf, h]
    rw [hsc]
    have hsum : (∑ g : Stab0, if pmAct g ⟨rep, hmem⟩ = ⟨rep, hmem⟩ then 1 else 0) =
        ∑ i : Fin 6 × Fin 6 × Fin 6 × Fin 6,
          if pmAct (stab0OfIdx i) ⟨rep, hmem⟩ = ⟨rep, hmem⟩ then 1 else 0 :=
      (Fintype.sum_equiv (Equiv.ofBijective stab0OfIdx stab0OfIdx_bijective) _ _
        fun _ ↦ rfl).symm
    rw [hsum]
    simp only [Fintype.sum_prod_type]
  refine ⟨hmem, hkey, hmin, ?_⟩
  have hos := card_orbit_mul_card_stab pmAct pmAct_one pmAct_mul ⟨rep, hmem⟩
  rw [card_stab0, ← hcnt] at hos
  have hpos : 0 < (scanPM a x y).2 := by
    by_contra hle; have h0 : (scanPM a x y).2 = 0 := by omega
    rw [h0, zero_mul] at hsz; omega
  exact Nat.eq_of_mul_eq_mul_right hpos (hos.trans (by rw [mul_comm]; exact hsz.symm))

private def pmChunk0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 17, 64, 0, 27), (1, 15, 65, 0, 324)]

private def pmChunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 19, 34, 2, 324), (1, 30, 49, 9, 27)]

private def pmChunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 24, 31, 5, 54), (11, 27, 52, 4, 648)]

private def pmChunk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 75, 175, 18, 648), (11, 102, 244, 40, 216)]

private def pmChunk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (17, 100, 246, 36, 216), (155, 166, 175, 6, 36)]

private def pmAll : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  pmChunk0 ++ pmChunk1 ++ pmChunk2 ++ pmChunk3 ++ pmChunk4

private lemma pmChunk0_ok : pmChunk0.all checkPMItem = true := rfl

private lemma pmChunk1_ok : pmChunk1.all checkPMItem = true := rfl

private lemma pmChunk2_ok : pmChunk2.all checkPMItem = true := rfl

private lemma pmChunk3_ok : pmChunk3.all checkPMItem = true := rfl

private lemma pmChunk4_ok : pmChunk4.all checkPMItem = true := rfl

private lemma pmAll_sorted : strictSortedKeys pmAll = true := rfl

private lemma pmAll_sum : (pmAll.map fun p ↦ p.2.2.2.2).sum = 2520 := rfl

private lemma pmAll_ok : ∀ item ∈ pmAll, checkPMItem item = true := by
  intro item hmem
  simp only [pmAll, List.mem_append] at hmem
  rcases hmem with (((h | h) | h) | h) | h
  · exact List.all_eq_true.mp pmChunk0_ok item h
  · exact List.all_eq_true.mp pmChunk1_ok item h
  · exact List.all_eq_true.mp pmChunk2_ok item h
  · exact List.all_eq_true.mp pmChunk3_ok item h
  · exact List.all_eq_true.mp pmChunk4_ok item h

/-- Pure-Mixed sum reduction: all 2,520 unordered mixed triples in `Matrix.triTree` collapse into
10 `Stab(0)`-orbits. -/
theorem sum_pureMixed_orbits :
    (triTree.triples.map fun s ↦ innerSum (0, 0, 0) s).sum =
      27 * innerSum (0, 0, 0) (0, 17, 64) +
      324 * innerSum (0, 0, 0) (1, 15, 65) +
      324 * innerSum (0, 0, 0) (1, 19, 34) +
      27 * innerSum (0, 0, 0) (1, 30, 49) +
      54 * innerSum (0, 0, 0) (11, 24, 31) +
      648 * innerSum (0, 0, 0) (11, 27, 52) +
      648 * innerSum (0, 0, 0) (11, 75, 175) +
      216 * innerSum (0, 0, 0) (11, 102, 244) +
      216 * innerSum (0, 0, 0) (17, 100, 246) +
      36 * innerSum (0, 0, 0) (155, 166, 175) := by
  have h1 : (triTree.triples.map fun s ↦ innerSum (0, 0, 0) s).sum =
      ∑ s : Tri2520, innerSum (0, 0, 0) s.val := by
    rw [← List.sum_toFinset _ triTree_sorted_spec.2.2]
    exact (Finset.sum_coe_sort _ _).symm
  rw [h1]
  have hcard : (Finset.univ : Finset Tri2520).card = 2520 := by
    rw [Finset.card_univ, Fintype.card_coe, List.toFinset_card_of_nodup triTree_sorted_spec.2.2,
      triTree_sorted_spec.1]
  let L : List (Tri2520 × ℕ) := pmAll.pmap
    (fun item h ↦ (⟨mkTriFin item.1 item.2.1 item.2.2.1, (checkPMItem_sound h).choose⟩,
      item.2.2.2.2)) (fun item hmem ↦ pmAll_ok item hmem)
  have hnd : (L.map fun p ↦ finTriKey p.1.val).Nodup := by
    have hmap : (L.map fun p ↦ finTriKey p.1.val) =
        pmAll.map fun p ↦ triKey p.1 p.2.1 p.2.2.1 := by
      simp only [L, List.map_pmap, List.pmap_eq_map]
      exact List.map_congr_left fun x hx ↦ (checkPMItem_sound (pmAll_ok x hx)).choose_spec.1
    rw [hmap]
    exact strictSortedKeys_nodup pmAll pmAll_sorted
  have hgood : ∀ p ∈ L, p.1 ∈ (Finset.univ : Finset Tri2520) ∧
      (∀ g : Stab0, finTriKey p.1.val ≤ finTriKey (pmAct g p.1).val) ∧
      (Finset.univ.image fun g : Stab0 ↦ pmAct g p.1).card = p.2 := by
    intro p hp
    rcases List.mem_pmap.mp hp with ⟨item, hmem, rfl⟩
    have hsp := (checkPMItem_sound (pmAll_ok item hmem)).choose_spec
    exact ⟨by simp only [Finset.mem_univ], hsp.2.1, hsp.2.2⟩
  have hsum : (L.map Prod.snd).sum = (Finset.univ : Finset Tri2520).card := by
    rw [hcard]
    have hm : L.map Prod.snd = pmAll.map fun p ↦ p.2.2.2.2 := by
      simp only [L, List.map_pmap, List.pmap_eq_map]
    rw [hm, pmAll_sum]
  have hcov := sum_eq_of_orbit_cover pmAct (fun s : Tri2520 ↦ finTriKey s.val)
    Finset.univ (fun s : Tri2520 ↦ innerSum (0, 0, 0) s.val)
    pmAct_one pmAct_mul (fun _ _ _ ↦ by simp only [Finset.mem_univ]) innerSum_pmAct L hnd hgood hsum
  rw [hcov]
  have hmapF : (L.map fun p ↦ p.2 * innerSum (0, 0, 0) p.1.val) =
      pmAll.map fun item ↦
        item.2.2.2.2 * innerSum (0, 0, 0) (mkTriFin item.1 item.2.1 item.2.2.1) := by
    simp only [L, List.map_pmap, List.pmap_eq_map]
  rw [hmapF]
  have hgen : ∀ F : Fin 280 × Fin 280 × Fin 280 → ℕ,
      (pmAll.map fun item ↦ item.2.2.2.2 * F (mkTriFin item.1 item.2.1 item.2.2.1)).sum =
        27 * F (0, 17, 64) + 324 * F (1, 15, 65) + 324 * F (1, 19, 34) +
        27 * F (1, 30, 49) + 54 * F (11, 24, 31) + 648 * F (11, 27, 52) +
        648 * F (11, 75, 175) + 216 * F (11, 102, 244) + 216 * F (17, 100, 246) +
        36 * F (155, 166, 175) := by
    intro F
    simp only [pmAll, pmChunk0, pmChunk1, pmChunk2, pmChunk3, pmChunk4,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    simp only [← add_assoc]
    rfl
  exact hgen (innerSum (0, 0, 0))

end PureMixedCovering

end Matrix
