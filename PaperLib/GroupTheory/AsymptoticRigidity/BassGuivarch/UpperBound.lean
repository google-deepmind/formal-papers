module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank

import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Degree
import PaperLib.GroupTheory.Nilpotent.Gruenberg
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import Mathlib.GroupTheory.Schreier

/-!
# The Bass–Guivarc'h Polynomial Growth Upper Bound

Pure-proof under standard Lean axioms of the Bass–Guivarc'h polynomial growth upper bound via the
isolator filtration of
the lower central series and signed Hall–Bass weighted commutator collection
(`Group.exists_cayleyGrowth_upper_bound_bassGuivarchStepSum`).

## Main declarations

* `Group.exists_cayleyGrowth_upper_bound_bassGuivarchStepSum`: unconditional (Lean with standard
  axioms) upper bound
  $\gamma_{G, S}(n) \le c_2 n^{D_{\mathrm{BG}}(\Gamma, s)}$ for any finite-index step-$s$
  nilpotent subgroup $\Gamma \le G$.
-/

@[expose] public section

open Set
open scoped Pointwise commutatorElement

namespace Group

/-! ### Bass–Guivarc'h Upper Bound via Isolator Filtration & Signed Collection -/

section BassGuivarchUpperBound

open PaperLib.Group
open scoped PaperLib.Group

private lemma list_prod_finRange {M : Type*} [CommMonoid M] (n : ℕ) (g : Fin n → M) :
    ((List.finRange n).map g).prod = ∏ j : Fin n, g j := by
  rw [← Fin.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma list_sum_finRange (n : ℕ) (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ j : Fin n, g j := by
  rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma sum_fin_succ_eq_Icc (s : ℕ) (g : ℕ → ℕ) :
    ∑ k' : Fin s, g (k'.val + 1) = ∑ k ∈ Finset.Icc 1 s, g k :=
  Finset.sum_bij (fun k' _ ↦ k'.val + 1) (fun k' _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k'.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)

private def isoFilt (H : Type*) [Group H] (k : ℕ) : Subgroup H :=
  (lowerCentralSeriesOne H k).isolator

private lemma isoFilt_antitone {H : Type*} [Group H] [IsLocallyNilpotent H] :
    Antitone (isoFilt H) := fun _ _ hmn _ hx ↦
  let ⟨e, he, hxe⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
  Subgroup.mem_isolator_iff_exists_pow_mem.mpr ⟨e, he, lowerCentralSeriesOne_antitone H hmn hxe⟩

private lemma commutator_isoFilt_le {H : Type*} [Group H] [IsLocallyNilpotent H] (i j : ℕ) :
    ⁅isoFilt H i, isoFilt H j⁆ ≤ isoFilt H (i + j) := by
  rw [Subgroup.commutator_le]; intro x hx y hy; set N := isoFilt H (i + j)
  have : N.Normal :=
    Subgroup.instNormalIsolatorOfIsLocallyNilpotent (lowerCentralSeriesOne H (i + j))
  have : IsMulTorsionFree (H ⧸ N) := QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
    (lowerCentralSeriesOne H (i + j)).powSaturated_isolator
  obtain ⟨a, ha, hxa⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
  obtain ⟨b, hb, hyb⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hy
  let π := QuotientGroup.mk' N
  have hπ_ab : Commute (π x ^ a) (π y ^ b) := commutatorElement_eq_one_iff_commute.mp <| by
    rw [← map_pow, ← map_pow, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact (lowerCentralSeriesOne H (i + j)).le_isolator <|
      commutator_lowerCentralSeriesOne_le H i j (Subgroup.commutator_mem_commutator hxa hyb)
  exact (QuotientGroup.eq_one_iff ⁅x, y⁆).mp <| (map_commutatorElement π x y).trans <|
    commutatorElement_eq_one_iff_commute.mpr <| (commute_of_commute_pow_of_isLocallyNilpotent ha
      (commute_of_commute_pow_of_isLocallyNilpotent hb hπ_ab).symm).symm

private lemma exists_isoFilt_quotient_equiv {H : Type*} [Group H] [Group.FG H] [IsNilpotent H]
    {k : ℕ} (hk : 1 ≤ k) :
    have : ((isoFilt H (k + 1)).subgroupOf (isoFilt H k)).Normal :=
      (Subgroup.instNormalIsolatorOfIsLocallyNilpotent
        (lowerCentralSeriesOne H (k + 1))).subgroupOf _
    Nonempty ((↥(isoFilt H k) ⧸ (isoFilt H (k + 1)).subgroupOf (isoFilt H k)) ≃*
      (Fin (lowerCentralFactorRank H k) → Multiplicative ℤ)) := by
  have : (isoFilt H (k + 1)).Normal :=
    Subgroup.instNormalIsolatorOfIsLocallyNilpotent (lowerCentralSeriesOne H (k + 1))
  let K := (isoFilt H (k + 1)).subgroupOf (isoFilt H k); let Qk := ↥(isoFilt H k) ⧸ K
  let : CommGroup Qk :=
    { (inferInstance : Group Qk) with
      mul_comm := by
        rintro ⟨x⟩ ⟨y⟩; apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        simpa [commutatorElement_def, mul_assoc] using isoFilt_antitone (by omega)
          (commutator_isoFilt_le k k
            (Subgroup.commutator_mem_commutator (inv_mem y.property) (inv_mem x.property))) }
  have : Group.FG ↥(isoFilt H k) := (Group.fg_iff_subgroup_fg (isoFilt H k)).mpr <|
    Subgroup.wellFoundedGT_iff_forall_fg.mp Subgroup.wellFoundedGT_of_fg_of_isNilpotent _
  have : Group.FG Qk := Group.fg_of_surjective (QuotientGroup.mk'_surjective K)
  have htfQk : IsMulTorsionFree Qk :=
    Group.isMulTorsionFree_iff_pow_eq_one.mpr fun m hm q hqm ↦
      QuotientGroup.induction_on q (fun x hx ↦ by
        have h1 : (QuotientGroup.mk (x ^ m) : ↥(isoFilt H k) ⧸ K) = 1 := by
          rw [QuotientGroup.mk_pow]; exact hx
        have hxpow : x.val ^ m ∈ isoFilt H (k + 1) := by
          simpa [K, Subgroup.mem_subgroupOf] using (QuotientGroup.eq_one_iff (x ^ m)).mp h1
        exact (QuotientGroup.eq_one_iff x).mpr
          (((lowerCentralSeriesOne H (k + 1)).powSaturated_isolator hxpow).resolve_left hm.ne')) hqm
  let φ : LowerCentralFactor H k →* Qk :=
    QuotientGroup.lift ((lowerCentralSeriesOne H (k + 1)).subgroupOf (lowerCentralSeriesOne H k))
      { toFun := fun x ↦ QuotientGroup.mk ⟨x.val,
          (lowerCentralSeriesOne H k).le_isolator x.property⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      fun _ hx ↦ (QuotientGroup.eq_one_iff _).mpr ((lowerCentralSeriesOne H (k + 1)).le_isolator hx)
  have : Group.FG (LowerCentralFactor H k) := fg_lowerCentralFactor H hk
  obtain ⟨Tor, _, _, ⟨eL⟩⟩ := exists_mulEquiv_pi_int_prod_finite (LowerCentralFactor H k)
  let ι : (Fin (lowerCentralFactorRank H k) → Multiplicative ℤ) →* Qk :=
    φ.comp (eL.symm.toMonoidHom.comp (MonoidHom.inl _ _))
  have hι_inj : Function.Injective ι := (injective_iff_map_eq_one ι).mpr fun f hf ↦ by
    obtain ⟨⟨x, hx⟩, hwx⟩ := QuotientGroup.mk_surjective (eL.symm (f, 1))
    have hmem : x ∈ isoFilt H (k + 1) := (QuotientGroup.eq_one_iff
      (⟨x, (lowerCentralSeriesOne H k).le_isolator hx⟩ : ↥(isoFilt H k))).mp <| by
        change φ (QuotientGroup.mk ⟨x, hx⟩) = 1; rw [hwx]; exact hf
    obtain ⟨m, hm, hxm⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hmem
    have hwpow : (eL.symm (f, 1)) ^ m = 1 := by
      rw [← hwx, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hxm
    ext i
    have hfi : (f i) ^ m = 1 := by
      have h1 := congrArg (fun p ↦ p.1 i) (congrArg eL hwpow)
      rw [map_pow, MulEquiv.apply_symm_apply, map_one] at h1
      exact h1
    exact (show m = 0 ∨ f i = 1 by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hfi).resolve_left hm.ne'
  have hfin_coker : Finite (Qk ⧸ ι.range) := by
    have : Group.FG (Qk ⧸ ι.range) := Group.fg_of_surjective (QuotientGroup.mk'_surjective ι.range)
    refine (finite_iff_mulTorsionFreeRank_eq_zero (Qk ⧸ ι.range)).mpr <|
      PaperLib.AddCommGroup.torsionFreeRank_eq_zero_of_isAddTorsion fun a ↦ ?_
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, hm, hxm⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp x.property
    let w : LowerCentralFactor H k := QuotientGroup.mk ⟨x.val ^ m, hxm⟩
    have hqm : (QuotientGroup.mk x : Qk) ^ m = φ w := by
      rw [← QuotientGroup.mk_pow]; exact congrArg QuotientGroup.mk (Subtype.ext (by simp))
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m * Nat.card Tor, Nat.mul_pos hm Nat.card_pos, Additive.toMul.injective ?_⟩
    rw [toMul_nsmul, toMul_zero, ← hq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_mul,
      hqm, ← map_pow]
    refine ⟨(eL w).1 ^ Nat.card Tor, ?_⟩
    change φ (eL.symm ((eL w).1 ^ Nat.card Tor, 1)) = φ (w ^ Nat.card Tor)
    congr 1; apply eL.injective; rw [MulEquiv.apply_symm_apply, map_pow]
    exact Prod.ext rfl pow_card_eq_one'.symm
  have hrk : mulTorsionFreeRank Qk = lowerCentralFactorRank H k := by
    rw [← mulTorsionFreeRank_eq_of_injective_of_finite_quotient ι hι_inj,
      mulTorsionFreeRank_pi_multiplicative_int]
  obtain ⟨T, _, _, ⟨eQ⟩⟩ := exists_mulEquiv_pi_int_prod_finite Qk; rw [hrk] at eQ
  have hT1 (t : T) : t = 1 := by
    have hpow : (eQ.symm (1, t)) ^ Nat.card T = 1 := by
      rw [← map_pow, show ((1 : Fin (lowerCentralFactorRank H k) → Multiplicative ℤ), t) ^
        Nat.card T = 1 from Prod.ext (one_pow _) pow_card_eq_one', map_one]
    exact congrArg Prod.snd (eQ.symm.injective <|
      (Group.isMulTorsionFree_iff_pow_eq_one.mp htfQk (Nat.card T) Nat.card_pos _ hpow).trans
        (map_one eQ.symm).symm)
  exact ⟨eQ.trans
    { toFun := Prod.fst, invFun := fun f ↦ (f, 1)
      left_inv := fun ⟨_, t⟩ ↦ Prod.ext rfl (hT1 t).symm, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }⟩

section SignedCollection

private def evalSignedLetter {Q : Type*} [Group Q] (B : List (Q × ℕ)) (x : Fin B.length × Bool) :
    Q := if x.2 then (B.get x.1).1⁻¹ else (B.get x.1).1

private def bgEvalWord {Q : Type*} [Group Q] (B : List (Q × ℕ))
    (W : List (Fin B.length × Bool)) : Q := (W.map (evalSignedLetter B)).prod

private def sWeightCount {Q : Type*} (B : List (Q × ℕ)) (w : ℕ)
    (W : List (Fin B.length × Bool)) : ℕ := W.countP fun x ↦ (B.get x.1).2 == w

private lemma sWeightCount_cons {Q : Type*} (B : List (Q × ℕ)) (w : ℕ) (x : Fin B.length × Bool)
    (W : List (Fin B.length × Bool)) :
    sWeightCount B w (x :: W) = sWeightCount B w W + if (B.get x.1).2 = w then 1 else 0 := by
  simp only [sWeightCount, List.countP_cons, beq_iff_eq]

private lemma sWeightCount_append {Q : Type*} (B : List (Q × ℕ)) (w : ℕ)
    (W₁ W₂ : List (Fin B.length × Bool)) :
    sWeightCount B w (W₁ ++ W₂) = sWeightCount B w W₁ + sWeightCount B w W₂ := by
  simp [sWeightCount, List.countP_append]

private lemma split_at_first_idx {M : ℕ} (t : Fin M) :
    ∀ W : List (Fin M × Bool), (∃ x ∈ W, x.1 = t) →
      ∃ pref b suff, W = pref ++ (t, b) :: suff ∧ ∀ x ∈ pref, x.1 ≠ t
  | [], ⟨_, hx, _⟩ => (List.not_mem_nil hx).elim
  | ⟨i, b⟩ :: xs, hx => by
    by_cases hxt : i = t
    · subst hxt; exact ⟨[], b, xs, rfl, fun _ hy ↦ (List.not_mem_nil hy).elim⟩
    · obtain ⟨y, hy, hyt⟩ := hx
      obtain ⟨pref, b', suff, rfl, hne⟩ := split_at_first_idx t xs <|
        (List.mem_cons.mp hy).elim (fun h ↦ absurd (by simpa [h] using hyt) hxt) fun h ↦ ⟨y, h, hyt⟩
      exact ⟨(i, b) :: pref, b', suff, rfl,
        fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ by simpa [h] using hxt) (hne y)⟩

private def sNextWeightBound (Lmax : ℕ) (K : ℕ → ℕ) (wt : ℕ) : ℕ → ℕ
  | w => if _ : w ≤ wt ∨ wt = 0 then K w else K w + K wt * (Lmax * ∑ u : Fin (w - wt),
      have : u.val + 1 < w := by omega
      sNextWeightBound Lmax K wt (u.val + 1))
termination_by w => w

private lemma sWeightCount_seq_le {Q : Type*} (B : List (Q × ℕ)) {Lmax wt k n : ℕ}
    (hwt : 1 ≤ wt) (hn : 1 ≤ n) {K : ℕ → ℕ} (hk : k ≤ K wt * n ^ wt)
    (seq : Fin (k + 1) → List (Fin B.length × Bool))
    (h0 : ∀ w : ℕ, 1 ≤ w → sWeightCount B w (seq 0) ≤ K w * n ^ w)
    (hlow : ∀ j : Fin k, ∀ w ≤ wt,
      sWeightCount B w (seq j.succ) ≤ sWeightCount B w (seq j.castSucc))
    (hhigh : ∀ j : Fin k, ∀ w, wt < w →
      sWeightCount B w (seq j.succ) ≤ sWeightCount B w (seq j.castSucc) +
        Lmax * ∑ u : Fin (w - wt), sWeightCount B (u.val + 1) (seq j.castSucc)) :
    ∀ w : ℕ, 1 ≤ w → ∀ i : Fin (k + 1),
      sWeightCount B w (seq i) ≤ sNextWeightBound Lmax K wt w * n ^ w := by
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw1 i; by_cases hle : w ≤ wt
    · rw [sNextWeightBound, dite_eq_left (Or.inl hle)]
      exact Fin.induction (h0 w hw1) (fun j hj ↦ (hlow j w hle).trans hj) i
    · push Not at hle; rw [sNextWeightBound, dite_eq_right (by omega)]
      set S : ℕ := ∑ u : Fin (w - wt), sNextWeightBound Lmax K wt (u.val + 1)
      have hstep : ∀ i : Fin (k + 1),
          sWeightCount B w (seq i) ≤ K w * n ^ w + (i : ℕ) * (Lmax * S * n ^ (w - wt)) :=
        Fin.induction (by simpa using h0 w hw1) fun j hj ↦ by
          have hsum : ∑ u : Fin (w - wt), sWeightCount B (u.val + 1) (seq j.castSucc) ≤
              S * n ^ (w - wt) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun u _ ↦
              (ih (u.val + 1) (by omega) (Nat.succ_pos _) j.castSucc).trans
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))
          exact (hhigh j w hle).trans <| (Nat.add_le_add hj
            ((Nat.mul_le_mul_left Lmax hsum).trans_eq (mul_assoc _ _ _).symm)).trans_eq
            (by rw [Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, Nat.add_assoc])
      have hpow : n ^ wt * n ^ (w - wt) = n ^ w := by rw [← pow_add, Nat.add_sub_of_le hle.le]
      exact (hstep i).trans <| (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ ((Nat.le_of_lt_succ i.isLt).trans hk)) _).trans_eq <|
        (by ring : K w * n ^ w + (K wt * n ^ wt) * (Lmax * S * n ^ (w - wt)) =
          K w * n ^ w + (K wt * (Lmax * S)) * (n ^ wt * n ^ (w - wt))).trans
          (by rw [hpow, Nat.add_mul])

private lemma collect_signed_words {Q : Type*} [Group Q] (B : List (Q × ℕ))
    (hwt_pos : ∀ i : Fin B.length, 1 ≤ (B.get i).2)
    (hwt_mono : ∀ i j : Fin B.length, i ≤ j → (B.get i).2 ≤ (B.get j).2)
    (commWord : (Fin B.length × Bool) → (Fin B.length × Bool) → List (Fin B.length × Bool))
    (Lmax : ℕ) (hLmax : ∀ s t, (commWord s t).length ≤ Lmax)
    (hcomm_eval : ∀ s t, t.1 < s.1 →
      evalSignedLetter B s * evalSignedLetter B t =
        evalSignedLetter B t * evalSignedLetter B s * bgEvalWord B (commWord s t))
    (hcomm_wt : ∀ s t, t.1 < s.1 →
      ∀ r ∈ commWord s t, (B.get s.1).2 + (B.get t.1).2 ≤ (B.get r.1).2) :
    ∃ C_exp : Fin B.length → ℕ, ∀ n, 1 ≤ n → ∀ W : List (Fin B.length × Bool),
      (∀ w, 1 ≤ w → sWeightCount B w W ≤ 1 * n ^ w) →
      ∃ e : Fin B.length → ℤ,
        (∀ i : Fin B.length, |e i| ≤ ((C_exp i * n ^ (B.get i).2 : ℕ) : ℤ)) ∧
        bgEvalWord B W = ((List.finRange B.length).map fun i ↦ (B.get i).1 ^ e i).prod := by
  have hpull : ∀ (t : Fin B.length × Bool) (pref : List (Fin B.length × Bool)),
      (∀ x ∈ pref, t.1 < x.1) → ∃ pref' : List (Fin B.length × Bool),
        bgEvalWord B pref * evalSignedLetter B t = evalSignedLetter B t * bgEvalWord B pref' ∧
        (∀ x ∈ pref', t.1 < x.1) ∧
        (∀ w ≤ (B.get t.1).2, sWeightCount B w pref' ≤ sWeightCount B w pref) ∧
        (∀ w, (B.get t.1).2 < w → sWeightCount B w pref' ≤ sWeightCount B w pref +
          Lmax * ∑ u : Fin (w - (B.get t.1).2), sWeightCount B (u.val + 1) pref) := fun t pref ↦ by
    induction pref with
    | nil => exact fun _ ↦ ⟨[], by simp [bgEvalWord], fun _ h ↦ (List.not_mem_nil h).elim,
        fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [sWeightCount]⟩
    | cons s rest ih =>
      intro hlt; have hs_gt : t.1 < s.1 := hlt s List.mem_cons_self
      obtain ⟨rest', heval_rest, hgt_rest, hle_low, hle_high⟩ :=
        ih fun x hx ↦ hlt x (List.mem_cons_of_mem s hx)
      have hgt_cw (r : Fin B.length × Bool) (hr : r ∈ commWord s t) : t.1 < r.1 := by
        by_contra! hle
        have := hcomm_wt s t hs_gt r hr; have := hwt_mono r.1 t.1 hle; have := hwt_pos s.1; omega
      have hcw0 (w : ℕ) (hw : w < (B.get s.1).2 + (B.get t.1).2) :
          sWeightCount B w (commWord s t) = 0 :=
        List.countP_eq_zero.mpr fun r hr ↦ by
          simp only [beq_iff_eq]; have := hcomm_wt s t hs_gt r hr; omega
      refine ⟨s :: (commWord s t ++ rest'), ?_, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hs_gt)
        fun hx1 ↦ (List.mem_append.mp hx1).elim (hgt_cw x) (hgt_rest x), fun w hw ↦ ?_,
        fun w hw ↦ ?_⟩
      · simp only [bgEvalWord, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
        rw [mul_assoc, show (List.map (evalSignedLetter B) rest).prod * evalSignedLetter B t =
          evalSignedLetter B t * (List.map (evalSignedLetter B) rest').prod from heval_rest,
          ← mul_assoc, hcomm_eval s t hs_gt, bgEvalWord, mul_assoc, mul_assoc]
      · rw [sWeightCount_cons, sWeightCount_append, sWeightCount_cons,
          hcw0 w (by have := hwt_pos s.1; omega), zero_add]
        exact Nat.add_le_add_right (hle_low w hw) _
      · rw [sWeightCount_cons, sWeightCount_append, sWeightCount_cons]
        have hcw_le : sWeightCount B w (commWord s t) ≤
            Lmax * ∑ u : Fin (w - (B.get t.1).2), if (B.get s.1).2 = u.val + 1 then 1 else 0 := by
          by_cases hsum : (B.get s.1).2 + (B.get t.1).2 ≤ w
          · have hs1 := hwt_pos s.1
            let u₀ : Fin (w - (B.get t.1).2) := ⟨(B.get s.1).2 - 1, by omega⟩
            have h1 : 1 ≤ ∑ u : Fin (w - (B.get t.1).2),
                if (B.get s.1).2 = u.val + 1 then 1 else 0 :=
              (ite_eq_left (t := 1) (e := 0)
                (show (B.get s.1).2 = u₀.val + 1 by
                  change (B.get s.1).2 = (B.get s.1).2 - 1 + 1; omega)).symm.trans_le <|
                Finset.single_le_sum (f := fun u : Fin (w - (B.get t.1).2) ↦
                  if (B.get s.1).2 = u.val + 1 then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₀)
            exact (List.countP_le_length.trans (hLmax s t)).trans (Nat.le_mul_of_pos_right Lmax h1)
          · rw [hcw0 w (by omega)]; exact Nat.zero_le _
        have hsum_cons : ∑ u : Fin (w - (B.get t.1).2), sWeightCount B (u.val + 1) (s :: rest) =
            (∑ u : Fin (w - (B.get t.1).2), sWeightCount B (u.val + 1) rest) +
              ∑ u : Fin (w - (B.get t.1).2), if (B.get s.1).2 = u.val + 1 then 1 else 0 := by
          simp_rw [sWeightCount_cons, Finset.sum_add_distrib]
        rw [hsum_cons, mul_add]; have := hle_high w hw; omega
  have hcollect_idx : ∀ (t : Fin B.length) (k : ℕ) (W : List (Fin B.length × Bool)),
      W.countP (fun x ↦ x.1 == t) = k → (∀ x ∈ W, t ≤ x.1) →
      ∃ (z : ℤ) (seq : Fin (k + 1) → List (Fin B.length × Bool)), |z| ≤ (k : ℤ) ∧ seq 0 = W ∧
        bgEvalWord B W = (B.get t).1 ^ z * bgEvalWord B (seq (Fin.last k)) ∧
        (∀ x ∈ seq (Fin.last k), t < x.1) ∧
        (∀ j : Fin k, ∀ w ≤ (B.get t).2,
          sWeightCount B w (seq j.succ) ≤ sWeightCount B w (seq j.castSucc)) ∧
        (∀ j : Fin k, ∀ w, (B.get t).2 < w →
          sWeightCount B w (seq j.succ) ≤ sWeightCount B w (seq j.castSucc) +
            Lmax * ∑ u : Fin (w - (B.get t).2), sWeightCount B (u.val + 1) (seq j.castSucc)) := by
    intro t k; induction k with
    | zero =>
      intro W hcnt hge
      exact ⟨0, fun _ ↦ W, by simp, rfl, by simp, fun x hx ↦
        lt_of_le_of_ne (hge x hx) fun heq ↦ by
          have := List.countP_eq_zero.mp hcnt x hx; simp [heq] at this,
        fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ k ih =>
      intro W hcnt hge
      have ⟨x, hx, hxt⟩ := List.countP_pos_iff.mp (by omega : 0 < W.countP (fun x ↦ x.1 == t))
      obtain ⟨pref, b, suff, rfl, hne⟩ := split_at_first_idx t W ⟨x, hx, beq_iff_eq.mp hxt⟩
      obtain ⟨pref', heval_p, hgt_p, hlow_p, hhigh_p⟩ := hpull (t, b) pref
        fun y hy ↦ lt_of_le_of_ne (hge y (List.mem_append_left _ hy)) (hne y hy).symm
      have hcnt' : (pref' ++ suff).countP (fun x ↦ x.1 == t) = k := by
        have hp0 : pref.countP (fun x ↦ x.1 == t) = 0 :=
          List.countP_eq_zero.mpr fun y hy ↦ by simp [hne y hy]
        have hp0' : pref'.countP (fun x ↦ x.1 == t) = 0 :=
          List.countP_eq_zero.mpr fun y hy ↦ by simp [(hgt_p y hy).ne']
        simp only [List.countP_append, List.countP_cons, beq_self_eq_true, ↓reduceIte, hp0,
          zero_add] at hcnt
        rw [List.countP_append, hp0', zero_add]; omega
      obtain ⟨z', seq', hz', hseq0, heval_k, hgt_last, hlow_k, hhigh_k⟩ := ih (pref' ++ suff) hcnt'
        fun y hy ↦ (List.mem_append.mp hy).elim (fun hp ↦ (hgt_p y hp).le)
          fun hs ↦ hge y (List.mem_append_right _ (List.mem_cons_of_mem _ hs))
      let δ : ℤ := if b then -1 else 1
      have hlast : @Fin.cons (k + 1) (fun _ ↦ List (Fin B.length × Bool))
          (pref ++ (t, b) :: suff) seq' (Fin.last (k + 1)) = seq' (Fin.last k) := by
        rw [← Fin.succ_last k, Fin.cons_succ]
      refine ⟨δ + z', Fin.cons (pref ++ (t, b) :: suff) seq', ?_, rfl, ?_, hlast ▸ hgt_last,
        fun j w hw ↦ Fin.cases ?_
          (fun i ↦ by simpa only [Fin.cons_succ, Fin.castSucc_succ] using hlow_k i w hw) j,
        fun j w hw ↦ Fin.cases ?_
          (fun i ↦ by simpa only [Fin.cons_succ, Fin.castSucc_succ] using hhigh_k i w hw) j⟩
      · exact (abs_add_le δ z').trans
          ((add_le_add (by cases b <;> simp [δ] : |δ| ≤ 1) hz').trans_eq (by push_cast; ring))
      · have heval1 : bgEvalWord B (pref ++ (t, b) :: suff) =
            evalSignedLetter B (t, b) * bgEvalWord B (pref' ++ suff) := by
          simp only [bgEvalWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            ← mul_assoc]
          rw [show (List.map (evalSignedLetter B) pref).prod * evalSignedLetter B (t, b) =
            evalSignedLetter B (t, b) * (List.map (evalSignedLetter B) pref').prod from heval_p,
            mul_assoc]
        rw [heval1, heval_k, show evalSignedLetter B (t, b) = (B.get t).1 ^ δ by
          cases b <;> simp [evalSignedLetter, δ], ← mul_assoc, ← zpow_add, hlast]
      · simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hseq0]
        rw [sWeightCount_append, sWeightCount_append, sWeightCount_cons]; have := hlow_p w hw; omega
      · simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hseq0]
        rw [sWeightCount_append, sWeightCount_append, sWeightCount_cons]
        have hsum_le : ∑ u : Fin (w - (B.get t).2), sWeightCount B (u.val + 1) pref ≤
            ∑ u : Fin (w - (B.get t).2), sWeightCount B (u.val + 1) (pref ++ (t, b) :: suff) :=
          Finset.sum_le_sum fun u _ ↦ by rw [sWeightCount_append]; exact Nat.le_add_right _ _
        have hhp := hhigh_p w hw; dsimp only at hhp
        have := Nat.mul_le_mul_left Lmax hsum_le; omega
  have hstep : ∀ m ≤ B.length, ∀ K : ℕ → ℕ, ∃ C_exp : Fin B.length → ℕ,
      ∀ n, 1 ≤ n → ∀ W : List (Fin B.length × Bool), (∀ x ∈ W, B.length - m ≤ x.1.val) →
        (∀ w, 1 ≤ w → sWeightCount B w W ≤ K w * n ^ w) → ∃ e : Fin B.length → ℤ,
          (∀ i : Fin B.length, B.length - m ≤ i.val →
            |e i| ≤ ((C_exp i * n ^ (B.get i).2 : ℕ) : ℤ)) ∧
          bgEvalWord B W = ((List.finRange B.length).drop (B.length - m) |>.map
            fun i ↦ (B.get i).1 ^ e i).prod := fun m ↦ by
    induction m with
    | zero =>
      intro _ _
      exact ⟨fun _ ↦ 0, fun _ _ W hge _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ by simp, by
        cases W with
        | nil => simp [bgEvalWord]
        | cons x _ => exact absurd (hge x List.mem_cons_self) (by have := x.1.isLt; omega)⟩⟩
    | succ m ih =>
      intro hm K; let M : ℕ := B.length; let t : Fin M := ⟨M - (m + 1), by omega⟩
      let wt : ℕ := (B.get t).2; have wt1 : 1 ≤ wt := hwt_pos t
      obtain ⟨C_tail, htail⟩ := ih (Nat.le_of_succ_le hm) (sNextWeightBound Lmax K wt)
      refine ⟨fun i ↦ if i = t then K wt else C_tail i, fun n hn W hge hbd ↦ ?_⟩
      have het_le : W.countP (fun x ↦ x.1 == t) ≤ K wt * n ^ wt :=
        (List.countP_mono_left fun x _ hx ↦ by
          simp only [beq_iff_eq] at hx ⊢; rw [hx]).trans (hbd wt wt1)
      obtain ⟨zt, seq, hzt, hseq0, heval_t, hgt_t, hlow, hhigh⟩ :=
        hcollect_idx t (W.countP fun x ↦ x.1 == t) W rfl fun x hx ↦ Fin.le_def.mpr (hge x hx)
      obtain ⟨e_tail, hetail_bd, heval_tail⟩ := htail n hn (seq (Fin.last _))
        (fun x hx ↦ by have : M - (m + 1) < x.1.val := hgt_t x hx; omega)
        (fun w hw1 ↦ sWeightCount_seq_le B wt1 hn het_le seq
          (fun w' hw' ↦ by rw [hseq0]; exact hbd w' hw') hlow hhigh w hw1 _)
      let e (i : Fin M) : ℤ := if i = t then zt else e_tail i
      refine ⟨e, fun i hi ↦ ?_, ?_⟩
      · by_cases hit : i = t
        · subst hit; simp only [e, ↓reduceIte]; exact hzt.trans (by exact_mod_cast het_le)
        · simp only [e, hit, ↓reduceIte]
          exact hetail_bd i (by have : i.val ≠ M - (m + 1) := fun h ↦ hit (Fin.ext h); omega)
      · have hdrop : (List.finRange M).drop (M - (m + 1)) =
            t :: (List.finRange M).drop (M - m) := by
          rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_finRange,
            show M - (m + 1) + 1 = M - m by omega]; rfl
        have hmap_eq : List.map (fun i ↦ (B.get i).1 ^ e i) ((List.finRange M).drop (M - m)) =
            List.map (fun i ↦ (B.get i).1 ^ e_tail i) ((List.finRange M).drop (M - m)) :=
          List.map_congr_left fun i hi ↦ by
            obtain ⟨j, _, heq⟩ := List.mem_iff_getElem.mp hi
            rw [List.getElem_drop, List.getElem_finRange] at heq
            have hit : i ≠ t := fun h ↦ by
              have h1 := congrArg Fin.val heq; simp only [Fin.val_cast] at h1
              have h2 := congrArg Fin.val h; dsimp only [t, M] at h1 h2; omega
            simp [e, hit]
        rw [heval_t, heval_tail, hdrop, List.map_cons, List.prod_cons, hmap_eq]
        simp only [e, ↓reduceIte]; rfl
  obtain ⟨C_exp, hC⟩ := hstep B.length le_rfl (fun _ ↦ 1)
  exact ⟨C_exp, fun n hn W hbd ↦
    let ⟨e, he, heval⟩ := hC n hn W (fun _ _ ↦ by simp) hbd
    ⟨e, fun i ↦ he i (by simp), by simpa using heval⟩⟩

private lemma prod_two_mul_add_one_le {ι : Type*} (s : Finset ι) (C w : ι → ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∏ i ∈ s, (2 * C i * n ^ w i + 1) ≤ (∏ i ∈ s, (2 * C i + 1)) * n ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    have hf : 2 * C a * n ^ w a + 1 ≤ (2 * C a + 1) * n ^ w a :=
      (Nat.add_le_add_left (Nat.one_le_pow (w a) n hn) _).trans_eq (by ring)
    exact (Nat.mul_le_mul hf ih).trans_eq (by ring)

end SignedCollection

private lemma exists_cayleyGrowth_upper_bound_self {H : Type*} [Group H] {T : Set H}
    (hT : IsFiniteSymmGenSet T) {s : ℕ} (hs : IsNilpotentOfStep H s) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n → (cayleyGrowth T n : ℝ) ≤ c₂ * (n : ℝ) ^ bassGuivarchStepSum H s := by
  classical
  have : Group.FG H := hT.fg; have : IsNilpotent H := hs.isNilpotent
  let N : Subgroup H := isoFilt H (s + 1)
  have hN_eq : N = periodicTorsion H := by
    change (lowerCentralSeriesOne H (s + 1)).isolator = periodicTorsion H
    rw [isNilpotentOfStep_iff.mp hs, periodicTorsion_eq_bot_isolator H]
  have : N.Normal := hN_eq ▸ inferInstance; have : Finite N := hN_eq ▸ inferInstance
  let Q := H ⧸ N; let π := QuotientGroup.mk' N; let J (k : ℕ) : Subgroup Q := (isoFilt H k).map π
  have hJ_anti : Antitone J := fun _ _ h ↦ Subgroup.map_mono (isoFilt_antitone h)
  have hJ1 : J 1 = ⊤ := by
    have hI1 : isoFilt H 1 = ⊤ := top_unique <| by
      rw [← lowerCentralSeriesOne_one H]; exact (lowerCentralSeriesOne H 1).le_isolator
    change (isoFilt H 1).map π = ⊤
    rw [hI1, Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)]
  have hJs1 : J (s + 1) = ⊥ := by
    change N.map π = ⊥; rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hJ_comm (i j : ℕ) : ⁅J i, J j⁆ ≤ J (i + j) := by
    change ⁅(isoFilt H i).map π, (isoFilt H j).map π⁆ ≤ (isoFilt H (i + j)).map π
    rw [← Subgroup.map_commutator]; exact Subgroup.map_mono (commutator_isoFilt_le i j)
  let r : ℕ → ℕ := lowerCentralFactorRank H
  have hJ_equiv (k' : Fin s) : ∃ g : Fin (r (k'.val + 1)) → Q, (∀ j, g j ∈ J (k'.val + 1)) ∧
      ∀ x ∈ J (k'.val + 1), ∃ c : Fin (r (k'.val + 1)) → ℤ,
        (((List.finRange (r (k'.val + 1))).map fun j ↦ g j ^ c j).prod)⁻¹ * x ∈
          J (k'.val + 2) := by
    have : ((isoFilt H (k'.val + 2)).subgroupOf (isoFilt H (k'.val + 1))).Normal :=
      (Subgroup.instNormalIsolatorOfIsLocallyNilpotent
        (lowerCentralSeriesOne H (k'.val + 2))).subgroupOf _
    obtain ⟨eI⟩ := exists_isoFilt_quotient_equiv (H := H) (Nat.succ_pos k'.val)
    let lift_b (j : Fin (r (k'.val + 1))) : ↥(isoFilt H (k'.val + 1)) :=
      (QuotientGroup.mk_surjective (eI.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))).choose
    have hlift_spec (j : Fin (r (k'.val + 1))) : QuotientGroup.mk (lift_b j) =
        eI.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)) :=
      (QuotientGroup.mk_surjective _).choose_spec
    refine ⟨fun j ↦ π (lift_b j).val, fun j ↦ ⟨(lift_b j).val, (lift_b j).property, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    let c (j : Fin (r (k'.val + 1))) : ℤ := (eI (QuotientGroup.mk ⟨y, hy⟩) j).toAdd
    let pH : ↥(isoFilt H (k'.val + 1)) :=
      ((List.finRange (r (k'.val + 1))).map fun j ↦ lift_b j ^ c j).prod
    have hp_map : (((List.finRange (r (k'.val + 1))).map fun j ↦ (π (lift_b j).val) ^ c j).prod) =
        π pH.val := by
      change _ = (π.comp (isoFilt H (k'.val + 1)).subtype) pH
      dsimp only [pH]; rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j _ ↦ by simp [map_zpow])
    have hp_eq : (QuotientGroup.mk pH : ↥(isoFilt H (k'.val + 1)) ⧸
        (isoFilt H (k'.val + 2)).subgroupOf (isoFilt H (k'.val + 1))) =
        QuotientGroup.mk ⟨y, hy⟩ := eI.injective <| by
      let : CommGroup (↥(isoFilt H (k'.val + 1)) ⧸
          (isoFilt H (k'.val + 2)).subgroupOf (isoFilt H (k'.val + 1))) :=
        { (inferInstance : Group _) with
          mul_comm := fun a b ↦ eI.injective (by rw [map_mul, map_mul, mul_comm]) }
      let qmk := QuotientGroup.mk' ((isoFilt H (k'.val + 2)).subgroupOf (isoFilt H (k'.val + 1)))
      have hq : qmk pH = ∏ j : Fin (r (k'.val + 1)), (QuotientGroup.mk (lift_b j)) ^ c j := by
        dsimp only [pH]; rw [map_list_prod, List.map_map, list_prod_finRange]
        exact Finset.prod_congr rfl fun j _ ↦ by change qmk (lift_b j ^ c j) = _; rw [map_zpow]; rfl
      change eI (qmk pH) = _; rw [hq, map_prod]; ext j
      simp_rw [map_zpow, hlift_spec, MulEquiv.apply_symm_apply]
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp [c, ← ofAdd_zsmul]
      · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij.symm]
      · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
    refine ⟨c, ?_⟩; rw [hp_map, ← map_inv, ← map_mul]
    exact ⟨pH.val⁻¹ * y, by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp hp_eq, rfl⟩
  choose g hg_mem hg_fac using hJ_equiv
  let B : List (Q × ℕ) := (List.finRange s).flatMap fun k' ↦
    (List.finRange (r (k'.val + 1))).map fun j ↦ (g k' j, k'.val + 1)
  have hB_mem (i : Fin B.length) : 1 ≤ (B.get i).2 ∧ (B.get i).1 ∈ J (B.get i).2 := by
    obtain ⟨k', -, hmem⟩ := List.mem_flatMap.mp (List.get_mem B i)
    obtain ⟨_, -, heq⟩ := List.mem_map.mp hmem; rw [← heq]; exact ⟨Nat.succ_pos _, hg_mem k' _⟩
  have hwt_mono (i j : Fin B.length) (hij : i ≤ j) : (B.get i).2 ≤ (B.get j).2 := by
    have haux : ∀ l : List (Fin s), l.Pairwise (· ≤ ·) →
        List.Pairwise (fun a b : Q × ℕ ↦ a.2 ≤ b.2) (l.flatMap fun k' ↦
          (List.finRange (r (k'.val + 1))).map fun j ↦ (g k' j, k'.val + 1)) := fun l hl ↦ by
      induction hl with
      | nil => simp
      | @cons k' _ hrel _ ih =>
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl),
          ih, fun a ha b hb ↦ ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨k'', hk'', hb'⟩ := List.mem_flatMap.mp hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'; exact Nat.succ_le_succ (hrel k'' hk'')
    exact (eq_or_lt_of_le hij).elim (· ▸ le_rfl) (List.pairwise_iff_get.mp
      (haux (List.finRange s)
        (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simp [Fin.le_def, h.le])) i j)
  choose idx hidx_eq using (fun (k' : Fin s) (j : Fin (r (k'.val + 1))) ↦
    List.mem_iff_get.mp <| List.mem_flatMap.mpr
      ⟨k', List.mem_finRange k', List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩ :
    ∀ (k' : Fin s) (j : Fin (r (k'.val + 1))), ∃ i : Fin B.length, B.get i = (g k' j, k'.val + 1))
  have hex_word : ∀ d ≤ s, ∀ x ∈ J (s + 1 - d), ∃ W : List (Fin B.length × Bool),
      bgEvalWord B W = x ∧ ∀ u ∈ W, s + 1 - d ≤ (B.get u.1).2 := fun d ↦ by
    induction d with
    | zero =>
      intro _ x hx; rw [Nat.sub_zero, hJs1, Subgroup.mem_bot] at hx; subst hx
      exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | succ d ih =>
      intro hd x hx; let k' : Fin s := ⟨s - (d + 1), by omega⟩
      have hk_eq : k'.val + 1 = s + 1 - (d + 1) := by dsimp only [k']; omega
      obtain ⟨c, hc⟩ := hg_fac k' x (hk_eq ▸ hx)
      let p := ((List.finRange (r (k'.val + 1))).map fun j ↦ g k' j ^ c j).prod
      obtain ⟨W₂, hW₂_eval, hW₂_wt⟩ := ih (Nat.le_of_succ_le hd) (p⁻¹ * x)
        (by rwa [show s + 1 - d = k'.val + 2 by dsimp only [k']; omega])
      let W₁ := (List.finRange (r (k'.val + 1))).flatMap fun j ↦
        List.replicate (c j).natAbs (idx k' j, decide (c j < 0))
      have hW₁_eval : bgEvalWord B W₁ = p := by
        have hrep (j : Fin (r (k'.val + 1))) :
            evalSignedLetter B (idx k' j, decide (c j < 0)) ^ (c j).natAbs = g k' j ^ c j := by
          by_cases hneg : c j < 0
          · simp only [hneg, decide_true, evalSignedLetter, ↓reduceIte,
              congrArg Prod.fst (hidx_eq k' j)]
            rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]
          · simp only [hneg, decide_false, evalSignedLetter, Bool.false_eq_true, ↓reduceIte,
              congrArg Prod.fst (hidx_eq k' j)]
            rw [← zpow_natCast, Int.natAbs_of_nonneg (not_lt.mp hneg)]
        have haux (l : List (Fin (r (k'.val + 1)))) : bgEvalWord B (l.flatMap fun j ↦
            List.replicate (c j).natAbs (idx k' j, decide (c j < 0))) =
            (l.map fun j ↦ g k' j ^ c j).prod := by
          induction l with
          | nil => rfl
          | cons j rest ih' =>
            simp only [List.flatMap_cons, bgEvalWord, List.map_append, List.prod_append,
              List.map_replicate, List.prod_replicate, hrep, List.map_cons, List.prod_cons]
            rw [← bgEvalWord, ih']
        exact haux _
      refine ⟨W₁ ++ W₂, ?_, fun u hu ↦ (List.mem_append.mp hu).elim (fun h1 ↦ by
        obtain ⟨j, -, hrep⟩ := List.mem_flatMap.mp h1
        rw [congrArg Prod.fst (List.eq_of_mem_replicate hrep), congrArg Prod.snd (hidx_eq k' j)]
        omega) fun h2 ↦ (by omega : s + 1 - (d + 1) ≤ s + 1 - d).trans (hW₂_wt u h2)⟩
      simp only [bgEvalWord, List.map_append, List.prod_append]
      rw [show (List.map (evalSignedLetter B) W₁).prod = p from hW₁_eval,
        show (List.map (evalSignedLetter B) W₂).prod = p⁻¹ * x from hW₂_eval, mul_inv_cancel_left]
  have hex_comm (a b : Fin B.length × Bool) (_ : b.1 < a.1) : ∃ W : List (Fin B.length × Bool),
      evalSignedLetter B a * evalSignedLetter B b =
        evalSignedLetter B b * evalSignedLetter B a * bgEvalWord B W ∧
      ∀ u ∈ W, (B.get a.1).2 + (B.get b.1).2 ≤ (B.get u.1).2 := by
    let c := ⁅(evalSignedLetter B a)⁻¹, (evalSignedLetter B b)⁻¹⁆
    have hletter_inv (u : Fin B.length × Bool) : (evalSignedLetter B u)⁻¹ ∈ J (B.get u.1).2 := by
      cases hu : u.2
      · simp only [evalSignedLetter, hu, Bool.false_eq_true, ↓reduceIte]
        exact Subgroup.inv_mem _ (hB_mem u.1).2
      · simp only [evalSignedLetter, hu, ↓reduceIte, inv_inv]; exact (hB_mem u.1).2
    have hc_mem := hJ_comm _ _ (Subgroup.commutator_mem_commutator (hletter_inv a) (hletter_inv b))
    have hid : evalSignedLetter B a * evalSignedLetter B b =
        evalSignedLetter B b * evalSignedLetter B a * c := by
      simp [c, commutatorElement_def, mul_assoc]
    by_cases hgt : s + 1 ≤ (B.get a.1).2 + (B.get b.1).2
    · have hc1 : c = 1 := Subgroup.mem_bot.mp (hJs1 ▸ hJ_anti hgt hc_mem)
      exact ⟨[], by rw [hid, hc1]; simp [bgEvalWord], fun _ h ↦ (List.not_mem_nil h).elim⟩
    · have ha1 := (hB_mem a.1).1; have hb1 := (hB_mem b.1).1
      obtain ⟨W, hW_eval, hW_wt⟩ := hex_word (s + 1 - ((B.get a.1).2 + (B.get b.1).2)) (by omega)
        c (by rwa [show s + 1 - (s + 1 - ((B.get a.1).2 + (B.get b.1).2)) =
          (B.get a.1).2 + (B.get b.1).2 by omega])
      exact ⟨W, by rw [hid, hW_eval], fun u hu ↦ by have := hW_wt u hu; omega⟩
  let commWord (a b : Fin B.length × Bool) : List (Fin B.length × Bool) :=
    if h : b.1 < a.1 then (hex_comm a b h).choose else []
  let Lmax : ℕ := Finset.univ.sup fun p : (Fin B.length × Bool) × (Fin B.length × Bool) ↦
    (commWord p.1 p.2).length
  obtain ⟨C_exp, hcollect⟩ := collect_signed_words B (fun i ↦ (hB_mem i).1) hwt_mono commWord Lmax
    (fun a b ↦ Finset.le_sup (f := fun p : (Fin B.length × Bool) × (Fin B.length × Bool) ↦
      (commWord p.1 p.2).length) (Finset.mem_univ (a, b)))
    (fun a b h ↦ by simp only [commWord, h, ↓reduceDIte]; exact (hex_comm a b h).choose_spec.1)
    (fun a b h ↦ by simp only [commWord, h, ↓reduceDIte]; exact (hex_comm a b h).choose_spec.2)
  let SB : Set Q := insert 1 (Set.range (evalSignedLetter B))
  have hSB : IsFiniteSymmGenSet SB :=
    ⟨(Set.finite_range _).insert 1, Set.mem_insert 1 _, by
      ext x; simp only [Set.mem_inv, SB, Set.mem_insert_iff, Set.mem_range, inv_eq_one]
      have hinv (i : Fin B.length) (b : Bool) :
          evalSignedLetter B (i, !b) = (evalSignedLetter B (i, b))⁻¹ := by
        cases b <;> simp [evalSignedLetter]
      exact ⟨fun h ↦ h.imp id fun ⟨⟨i, b⟩, hb⟩ ↦ ⟨⟨i, !b⟩, by rw [hinv, hb, inv_inv]⟩,
        fun h ↦ h.imp id fun ⟨⟨i, b⟩, hb⟩ ↦ ⟨⟨i, !b⟩, by rw [hinv, hb]⟩⟩,
      eq_top_iff.mpr fun q _ ↦ by
        obtain ⟨W, rfl, -⟩ := hex_word s le_rfl q (by rwa [Nat.add_sub_cancel_left, hJ1])
        exact Subgroup.list_prod_mem _ fun y hy ↦ by
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
          exact Subgroup.subset_closure (Set.mem_insert_of_mem 1 ⟨u, rfl⟩)⟩
  have hsum_wt : ∑ i : Fin B.length, (B.get i).2 = bassGuivarchStepSum H s := by
    rw [show ∑ i : Fin B.length, (B.get i).2 = (B.map Prod.snd).sum by
      rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp]
    have hflat (l : List (Fin s)) : ((l.flatMap fun k' ↦ (List.finRange (r (k'.val + 1))).map
        fun j ↦ (g k' j, k'.val + 1)).map Prod.snd).sum =
        (l.map fun k' ↦ (k'.val + 1) * r (k'.val + 1)).sum := by
      induction l <;> simp [Function.comp_def, List.map_const', mul_comm, *]
    rw [hflat (List.finRange s), list_sum_finRange, bassGuivarchStepSum_def,
      sum_fin_succ_eq_Icc s fun k ↦ k * r k]
  have hSB_ball_word : ∀ {n : ℕ} {q : Q}, q ∈ cayleyBall SB n →
      ∃ W : List (Fin B.length × Bool), bgEvalWord B W = q ∧ W.length ≤ n := fun {n} ↦ by
    induction n with
    | zero =>
      intro q hq; rw [cayleyBall_zero, Set.mem_singleton_iff] at hq; exact ⟨[], hq.symm, le_rfl⟩
    | succ n ih =>
      intro q hq; rw [cayleyBall_succ] at hq; obtain ⟨u, hu, v, hv, rfl⟩ := hq
      obtain ⟨W, rfl, hlen⟩ := ih hu
      rcases Set.mem_insert_iff.mp hv with rfl | ⟨a, rfl⟩
      · exact ⟨W, by simp, hlen.trans (Nat.le_succ n)⟩
      · exact ⟨W ++ [a], by simp [bgEvalWord], by simpa using Nat.succ_le_succ hlen⟩
  let C_tot : ℕ := ∏ i : Fin B.length, (2 * C_exp i + 1)
  have hSB_bd (n : ℕ) (hn : 1 ≤ n) :
      (cayleyGrowth SB n : ℝ) ≤ (C_tot : ℝ) * (n : ℝ) ^ bassGuivarchStepSum H s := by
    let box : Finset (Fin B.length → ℤ) := Fintype.piFinset fun i : Fin B.length ↦
      Finset.Icc (-((C_exp i * n ^ (B.get i).2 : ℕ) : ℤ)) ((C_exp i * n ^ (B.get i).2 : ℕ) : ℤ)
    have hsub : cayleyBall SB n ⊆ (box.image (fun e : Fin B.length → ℤ ↦
        ((List.finRange B.length).map fun i ↦ (B.get i).1 ^ e i).prod) : Set Q) := fun q hq ↦ by
      obtain ⟨W, rfl, hlen⟩ := hSB_ball_word hq
      obtain ⟨e, he_bd, heval⟩ := hcollect n hn W fun w hw ↦
        (List.countP_le_length.trans hlen).trans <| by
          rw [one_mul]; exact (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn hw)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Icc.mpr (abs_le.mp (he_bd i)), heval.symm⟩)
    exact_mod_cast show cayleyGrowth SB n ≤ C_tot * n ^ bassGuivarchStepSum H s by
      rw [cayleyGrowth_def, ← cayleyBall_def]
      refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]; refine Finset.card_image_le.trans ?_; rw [Fintype.card_piFinset]
      have hcard_i (i : Fin B.length) : (Finset.Icc (-((C_exp i * n ^ (B.get i).2 : ℕ) : ℤ))
          ((C_exp i * n ^ (B.get i).2 : ℕ) : ℤ)).card = 2 * C_exp i * n ^ (B.get i).2 + 1 := by
        rw [Int.card_Icc, sub_neg_eq_add,
          (fun m : ℕ ↦ by omega : ∀ m : ℕ, ((m : ℤ) + 1 + (m : ℤ)).toNat = 2 * m + 1)]; ring
      simp_rw [hcard_i, ← hsum_wt]
      exact prod_two_mul_add_one_le Finset.univ C_exp (fun i ↦ (B.get i).2) hn
  have : Finite π.ker := by simpa [π, QuotientGroup.ker_mk']
  exact exists_upper_bound_of_growthLe
    (growthEquiv_iff.mp <|
      growthEquiv_cayleyGrowth_of_surjective_of_finite_ker π (QuotientGroup.mk'_surjective N)
        hT hSB).2
    (by exact_mod_cast Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ Nat.succ_pos (2 * C_exp i))
    hSB_bd

/-- **Bass–Guivarc'h Upper Bound** (under standard Lean axioms): for every group `G`, finite
symmetric generating set
`S` (`1 ∈ S`), and finite-index step-`s` nilpotent subgroup `Γ ≤ G`, there exists `c₂ > 0` such
that `cayleyGrowth S n ≤ c₂ * n ^ (bassGuivarchStepSum Γ s)` for all `n ≥ 1`. -/
theorem exists_cayleyGrowth_upper_bound_bassGuivarchStepSum {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (Γ : Subgroup G) [Γ.FiniteIndex] {s : ℕ}
    (hs : IsNilpotentOfStep Γ s) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n → (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ bassGuivarchStepSum Γ s := by
  have : Group.FG G := hS.fg; have : Group.FG Γ := inferInstance
  obtain ⟨T, hT⟩ := exists_isFiniteSymmGenSet Γ
  obtain ⟨c₂, hc₂, hupper⟩ := exists_cayleyGrowth_upper_bound_self hT hs
  exact exists_upper_bound_of_growthLe
    (growthEquiv_iff.mp (growthEquiv_cayleyGrowth_of_finiteIndex hS hT)).2 hc₂ hupper

end BassGuivarchUpperBound
end Group
