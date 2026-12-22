module

public import PaperLib.RingTheory.Artinian.CEPRing
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.TrivSqZeroExt

import PaperLib.RingTheory.Artinian.CEPRingArtinian.Semiartinian
import PaperLib.RingTheory.Artinian.Semiartinian.Basic
import PaperLib.RingTheory.SimpleModule.Socle
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Artinianity of CEP Rings (Jain–López-Permouth and Gómez Pardo–Guil Asensio)

Every left CEP ring (a ring whose cyclic left modules all embed essentially into projective left
modules) is left Artinian, and dually every right CEP ring is right Artinian.

## Main declarations

* `Ring.isArtinianRing_of_isLeftCEPRing`: every left CEP ring is left Artinian
  (Jain–López-Permouth 1990, Theorem 5, and Gómez Pardo–Guil Asensio 1997, Theorem 3.7).
* `Ring.isArtinianRing_op_of_isRightCEPRing`: opposite-ring corollary showing that every right CEP
  ring is right Artinian.
* `Ring.isArtinianRing_and_isLeftCEPRing_zmod_four`,
  `Ring.isArtinianRing_op_and_isRightCEPRing_zmod_four`,
  `Ring.not_isLeftCEPRing_and_not_isArtinianRing_int`,
  `Ring.isArtinianRing_and_not_isLeftCEPRing_trivSqZeroExt_rat_prod`: concrete examples and
  counterexamples.

## References

* Nasief Khlaif, Mohammad Saleh, *Further Notes on Tightness*, arXiv:2411.12410 (2025) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace Ring

private theorem geom_sum_one_sub {R : Type u} [Ring R] (d : R) (N : ℕ) :
    ((1 - d) * ∑ k ∈ Finset.range N, d ^ k = 1 - d ^ N) ∧
    ((∑ k ∈ Finset.range N, d ^ k) * (1 - d) = 1 - d ^ N) := by
  induction N with
  | zero => simp
  | succ m ih =>
    constructor
    · rw [Finset.sum_range_succ, mul_add, ih.1, sub_mul, one_mul, ← pow_succ',
        sub_add_sub_cancel]
    · rw [Finset.sum_range_succ, add_mul, ih.2, mul_sub, mul_one, ← pow_succ,
        sub_add_sub_cancel]

private theorem exists_jacobson_filtration_and_nilpotent {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) :
    ∃ (N0 : ℕ) (I : ℕ → Ideal R),
      I 0 = Ring.jacobson R ∧
      I N0 = ⊥ ∧
      (∀ k : ℕ, I k ≤ Ring.jacobson R) ∧
      (∀ (k : ℕ) {j x : R}, j ∈ Ring.jacobson R → x ∈ I k → j * x ∈ I (k + 1)) ∧
      (∀ j ∈ Ring.jacobson R, j ^ (N0 + 1) = 0) := by
  classical
  have : PaperLib.Module.IsSemiartinian R R := isSemiartinian_of_isLeftCEPRing hCEP
  have h_tnil : ∀ (u : ℕ → R), (∀ n, u n ∈ Ring.jacobson R) →
      ∃ n : ℕ, Nat.rec (motive := fun _ ↦ R) 1 (fun k prev ↦ u k * prev) n = 0 := by
    intro u hu
    let c : ℕ → R := Nat.rec 1 (fun k prev ↦ u k * prev)
    by_contra hno
    push Not at hno
    let Zset : Set (Ideal R) := {K : Ideal R | ∀ n : ℕ, c n ∉ K}
    have hbot_mem : (⊥ : Ideal R) ∈ Zset := fun n hn ↦
      hno n ((Submodule.mem_bot R).mp hn)
    have hchain : ∀ ch ⊆ Zset, IsChain (· ≤ ·) ch → ∀ K0 ∈ ch,
        ∃ ub ∈ Zset, ∀ K ∈ ch, K ≤ ub := fun ch hchS hch K0 hK0 ↦ by
      refine ⟨sSup ch, fun n hn ↦ ?_, fun _ hK ↦ le_sSup hK⟩
      obtain ⟨K, hKc, hnK⟩ :=
        (Submodule.mem_sSup_of_directed ⟨K0, hK0⟩ hch.directedOn).mp hn
      exact hchS hKc n hnK
    obtain ⟨Kstar, _, hKstar⟩ := zorn_le_nonempty₀ Zset hchain ⊥ hbot_mem
    have hK_ne_top : Kstar ≠ ⊤ := fun htop ↦
      hKstar.1 0 (htop ▸ Submodule.mem_top)
    have hsoc_ne : TauCeti.socle R (R ⧸ Kstar) ≠ ⊥ :=
      PaperLib.Module.IsSemiartinian.socle_quotient_ne_bot Kstar hK_ne_top
    obtain ⟨q0, hq0_soc, hq0_ne⟩ := (Submodule.ne_bot_iff _).mp hsoc_ne
    obtain ⟨r0, hr0_eq⟩ := Submodule.Quotient.mk_surjective Kstar q0
    let S : Ideal R := Submodule.comap Kstar.mkQ (TauCeti.socle R (R ⧸ Kstar))
    have hK_le_S : Kstar ≤ S := fun x hx ↦ by
      change Kstar.mkQ x ∈ TauCeti.socle R (R ⧸ Kstar)
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Kstar).mpr hx]
      exact Submodule.zero_mem _
    have hr0_S : r0 ∈ S := by
      change Submodule.Quotient.mk r0 ∈ TauCeti.socle R (R ⧸ Kstar)
      rwa [hr0_eq]
    have hr0_notK : r0 ∉ Kstar := fun hK ↦
      hq0_ne (hr0_eq ▸ (Submodule.Quotient.mk_eq_zero Kstar).mpr hK)
    have hnot_Z : S ∉ Zset := fun hSZ ↦ hr0_notK (hKstar.2 hSZ hK_le_S hr0_S)
    have hex_k : ∃ k : ℕ, c k ∈ S := by
      by_contra hall
      push Not at hall
      exact hnot_Z hall
    obtain ⟨k, hckS⟩ := hex_k
    have : IsSemisimpleModule R (TauCeti.socle R (R ⧸ Kstar)) :=
      TauCeti.isSemisimpleModule_socle
    have hann := IsSemisimpleModule.jacobson_le_annihilator R
      (TauCeti.socle R (R ⧸ Kstar)) (hu k)
    have hkill : u k • (⟨Kstar.mkQ (c k), hckS⟩ : TauCeti.socle R (R ⧸ Kstar)) = 0 :=
      Module.mem_annihilator.mp hann _
    have hmk_next : Kstar.mkQ (c (k + 1)) = 0 := by
      change Kstar.mkQ (u k * c k) = 0
      rw [← smul_eq_mul, Kstar.mkQ.map_smul]
      exact congrArg Subtype.val hkill
    exact hKstar.1 (k + 1) ((Submodule.Quotient.mk_eq_zero Kstar).mp hmk_next)
  obtain ⟨F0, hF0⟩ := exists_finset_leftAnnihilator_of_isLeftCEPRing hCEP (TauCeti.socle R R)
  have hF0_J : ∀ z ∈ F0, z ∈ Ring.jacobson R := fun z hz ↦
    rightAnnihilator_socle_le_jacobson_of_isLeftCEPRing hCEP (fun s hs ↦ (hF0 s).mp hs z hz)
  let revProd : List F0 → R := fun w ↦ (w.reverse.map Subtype.val).prod
  have hrev_append : ∀ p u : List F0, revProd (p ++ u) = revProd u * revProd p := fun p u ↦ by
    simp [revProd, List.reverse_append, List.prod_append]
  have hex_N0 : ∃ N0 : ℕ, ∀ w : List F0, w.length = N0 → revProd w = 0 := by
    by_contra hall_N
    push Not at hall_N
    choose w_len hw_len hw_ne using hall_N
    let Ext : List F0 → Set (List F0) := fun p ↦ {u : List F0 | revProd (p ++ u) ≠ 0}
    have hInf_nil : (Ext []).Infinite := by
      apply Set.infinite_coe_iff.mp
      refine Infinite.of_injective
        (fun N : ℕ ↦ (⟨w_len N, by simpa [Ext] using hw_ne N⟩ : Ext [])) ?_
      intro N₁ N₂ h
      have hval : w_len N₁ = w_len N₂ := congrArg Subtype.val h
      rw [← hw_len N₁, ← hw_len N₂, hval]
    have hstep : ∀ p : List F0, (Ext p).Infinite → ∃ z : F0, (Ext (p ++ [z])).Infinite := by
      intro p hpInf
      by_contra hno_z
      push Not at hno_z
      have hsub : Ext p ⊆ ({[]} : Set (List F0)) ∪
          ⋃ z : F0, (List.cons z) '' Ext (p ++ [z]) := by
        intro u hu
        cases u with
        | nil => exact Or.inl rfl
        | cons z u' =>
          refine Or.inr (Set.mem_iUnion.mpr ⟨z, u', ?_, rfl⟩)
          change revProd ((p ++ [z]) ++ u') ≠ 0
          rw [List.append_assoc]
          exact hu
      have hfin_union : (({[]} : Set (List F0)) ∪
          ⋃ z : F0, (List.cons z) '' Ext (p ++ [z])).Finite :=
        (Set.finite_singleton []).union
          (Set.finite_iUnion fun z : F0 ↦ (hno_z z).image (List.cons z))
      exact hpInf (hfin_union.subset hsub)
    let seq : ℕ → {p : List F0 // (Ext p).Infinite} :=
      Nat.rec ⟨[], hInf_nil⟩ fun _ prev ↦
        ⟨prev.val ++ [Classical.choose (hstep prev.val prev.property)],
          Classical.choose_spec (hstep prev.val prev.property)⟩
    let z_seq : ℕ → F0 := fun n ↦ Classical.choose (hstep (seq n).val (seq n).property)
    have hseq_prod : ∀ n : ℕ, revProd (seq n).val =
        Nat.rec (motive := fun _ ↦ R) 1 (fun k prev ↦ (z_seq k).val * prev) n := by
      intro n
      induction n with
      | zero => simp [seq, revProd]
      | succ k ih =>
        change revProd ((seq k).val ++ [z_seq k]) = (z_seq k).val * _
        rw [hrev_append, ← ih]
        simp [revProd]
    obtain ⟨n0, hn0⟩ :=
      h_tnil (fun n ↦ (z_seq n).val) (fun n ↦ hF0_J (z_seq n).val (z_seq n).property)
    obtain ⟨u0, hu0⟩ := (seq n0).property.nonempty
    apply hu0
    rw [hrev_append, hseq_prod n0, hn0, mul_zero]
  obtain ⟨N0, hN0_rev⟩ := hex_N0
  have hN0 : ∀ w : List F0, w.length = N0 → (w.map Subtype.val).prod = 0 := fun w hw ↦ by
    have h := hN0_rev w.reverse (by simpa using hw)
    simpa [revProd] using h
  let P_ann : ℕ → R → Prop := fun t x ↦
    ∀ w : List F0, w.length = t → x * (w.map Subtype.val).prod = 0
  have hP_zero : ∀ t : ℕ, P_ann t 0 := fun _ _ _ ↦ zero_mul _
  have hP_add : ∀ {t : ℕ} {a b : R}, P_ann t a → P_ann t b → P_ann t (a + b) :=
    fun ha hb w hw ↦ by rw [add_mul, ha w hw, hb w hw, add_zero]
  have hP_mul_left : ∀ {t : ℕ} {r a : R}, P_ann t a → P_ann t (r * a) :=
    fun ha w hw ↦ by rw [mul_assoc, ha w hw, mul_zero]
  have hP_step : ∀ {t : ℕ} {j x : R}, j ∈ Ring.jacobson R → P_ann (t + 1) x → P_ann t (j * x) := by
    intro t j x hj hx w hw
    have hsoc : x * (w.map Subtype.val).prod ∈ TauCeti.socle R R := by
      refine (hF0 _).mpr fun z hz ↦ ?_
      let wz : F0 := ⟨z, hz⟩
      have hlen : (w ++ [wz]).length = t + 1 := by simp [hw]
      have hprod := hx (w ++ [wz]) hlen
      simpa [wz, List.map_append, List.prod_append, mul_assoc] using hprod
    rw [mul_assoc]
    exact (mem_jacobson_iff_mul_socle_eq_zero hCEP j).mp hj _ hsoc
  let I : ℕ → Ideal R := fun k ↦
    { carrier := {x : R | x ∈ Ring.jacobson R ∧ P_ann (N0 - k) x}
      add_mem' := fun ha hb ↦ ⟨(Ring.jacobson R).add_mem ha.1 hb.1, hP_add ha.2 hb.2⟩
      zero_mem' := ⟨(Ring.jacobson R).zero_mem, hP_zero _⟩
      smul_mem' := fun r {_} ha ↦ ⟨(Ring.jacobson R).smul_mem r ha.1, hP_mul_left ha.2⟩ }
  have hI0 : I 0 = Ring.jacobson R := by
    ext x
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
    rw [Nat.sub_zero]
    intro w hw
    rw [hN0 w hw, mul_zero]
  have hIN0 : I N0 = ⊥ := by
    refine le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot R).mpr ?_
    have h0 := hx.2 [] (Nat.sub_self N0).symm
    simpa using h0
  have hI_mul : ∀ (k : ℕ) {j x : R}, j ∈ Ring.jacobson R → x ∈ I k → j * x ∈ I (k + 1) := by
    intro k j x hj hx
    refine ⟨(Ring.jacobson R).smul_mem j hx.1, ?_⟩
    by_cases hk : k < N0
    · have heq : N0 - k = (N0 - (k + 1)) + 1 := by omega
      exact hP_step hj (heq ▸ hx.2)
    · have hsub0 : N0 - k = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hk)
      have hx0 : x = 0 := by simpa using hx.2 [] hsub0.symm
      rw [hx0, mul_zero]
      exact hP_zero _
  have hJ_pow : ∀ j ∈ Ring.jacobson R, j ^ (N0 + 1) = 0 := by
    intro j hj
    have hmem : ∀ k : ℕ, j ^ (k + 1) ∈ I k := by
      intro k
      induction k with
      | zero =>
        rw [zero_add, pow_one, hI0]
        exact hj
      | succ m ih =>
        rw [pow_succ' j (m + 1)]
        exact hI_mul m hj ih
    have hN0_mem := hmem N0
    rw [hIN0] at hN0_mem
    exact (Submodule.mem_bot R).mp hN0_mem
  exact ⟨N0, I, hI0, hIN0, fun _ _ hx ↦ hx.1, hI_mul, hJ_pow⟩

private theorem exists_idempotent_of_isSimpleModule_quotient_jacobson {R : Type u} [Ring R]
    (T : Ideal (R ⧸ Ring.jacobson R)) [hT : IsSimpleModule (R ⧸ Ring.jacobson R) T] :
    ∃ ebar ∈ T, ebar ≠ 0 ∧ ebar * ebar = ebar ∧
      Ideal.span ({ebar} : Set (R ⧸ Ring.jacobson R)) = T := by
  classical
  let J : Ideal R := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hnot_sq0 : ¬ (∀ x ∈ T, ∀ y ∈ T, x * y = 0) := by
    intro hsq0
    have : Nontrivial T := hT.nontrivial
    obtain ⟨⟨t0, ht0⟩, ht0_ne⟩ := exists_ne (0 : T)
    obtain ⟨r0, hr0⟩ := Ideal.Quotient.mk_surjective t0
    have hr0_J : r0 ∈ J := by
      rw [show J = Ring.jacobson R from rfl, ← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro y
      let u : R := y * r0
      have huT : π u ∈ T := by
        change π (y * r0) ∈ T
        rw [map_mul, hr0]
        exact T.smul_mem (π y) ht0
      have hu2_J : u * u ∈ Ring.jacobson R := by
        apply (Ideal.Quotient.eq_zero_iff_mem).mp
        change π (u * u) = 0
        rw [map_mul]
        exact hsq0 (π u) huT (π u) huT
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hu2_J
      obtain ⟨w, hw0⟩ := hu2_J (-1)
      have hw : w * (1 - u * u) = 1 := by
        have h1 : w * (-1) * (u * u) + w - 1 = 0 := Ideal.mem_bot.mp hw0
        have h2 : w * (1 - u * u) - 1 = w * (-1) * (u * u) + w - 1 := by
          rw [mul_sub, mul_one, mul_neg_one, neg_mul]
          abel
        exact sub_eq_zero.mp (h2.trans h1)
      refine ⟨w * (1 - u), Ideal.mem_bot.mpr ?_⟩
      have hfac : (1 - u) * (1 + u) = 1 - u * u := by
        rw [sub_mul, one_mul, mul_add, mul_one]
        abel
      calc (w * (1 - u)) * y * r0 + w * (1 - u) - 1
          = (w * (1 - u)) * (1 + u) - 1 := by
            dsimp only [u]
            rw [mul_add, mul_one, mul_assoc (w * (1 - (y * r0))) y r0, add_comm]
        _ = w * ((1 - u) * (1 + u)) - 1 := by rw [mul_assoc]
        _ = w * (1 - u * u) - 1 := by rw [hfac]
        _ = 0 := by rw [hw, sub_self]
    exact ht0_ne (Subtype.ext (by
      change t0 = 0
      rw [← hr0]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr0_J))
  push Not at hnot_sq0
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := hnot_sq0
  let μ : T →ₗ[R ⧸ J] T :=
    { toFun := fun x ↦ ⟨x.val * t2, T.smul_mem x.val ht2⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x.val y.val t2)
      map_smul' := fun b x ↦ Subtype.ext (mul_assoc b x.val t2) }
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    ht12 (congrArg Subtype.val (LinearMap.congr_fun h0 ⟨t1, ht1⟩))
  have hμ_inj : Function.Injective μ :=
    LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker μ)).resolve_right fun htop ↦
      hμ_ne (LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
  have hμ_surj : Function.Surjective μ := fun y ↦ by
    have htop : LinearMap.range μ = ⊤ :=
      (eq_bot_or_eq_top (LinearMap.range μ)).resolve_left fun hbot ↦ hμ_ne <|
        LinearMap.ext fun x ↦ by
          have hm : μ x ∈ LinearMap.range μ := ⟨x, rfl⟩
          rw [hbot] at hm
          exact (Submodule.mem_bot _).mp hm
    have hm : y ∈ LinearMap.range μ := htop ▸ Submodule.mem_top
    exact hm
  obtain ⟨⟨ebar, hebar_T⟩, hebar_t2⟩ := hμ_surj ⟨t2, ht2⟩
  have hebar_mul : ebar * t2 = t2 := congrArg Subtype.val hebar_t2
  have hebar_ne : ebar ≠ 0 := fun h0 ↦ ht12 <| by
    have ht20 : t2 = 0 := by rw [← hebar_mul, h0, zero_mul]
    rw [ht20, mul_zero]
  have hebar_idem : ebar * ebar = ebar := by
    have hker : μ ⟨ebar * ebar - ebar, T.sub_mem (T.smul_mem ebar hebar_T) hebar_T⟩ = 0 := by
      apply Subtype.ext
      change (ebar * ebar - ebar) * t2 = 0
      rw [sub_mul, mul_assoc, hebar_mul, hebar_mul, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val (hμ_inj (hker.trans μ.map_zero.symm)))
  have hspan_eq : Ideal.span ({ebar} : Set (R ⧸ J)) = T := by
    have hle : Ideal.span ({ebar} : Set (R ⧸ J)) ≤ T :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hebar_T)
    let sub : Submodule (R ⧸ J) T :=
      Submodule.comap T.subtype (Ideal.span ({ebar} : Set (R ⧸ J)))
    rcases eq_bot_or_eq_top sub with hbot | htop
    · exfalso
      have hm : (⟨ebar, hebar_T⟩ : T) ∈ sub := Ideal.mem_span_singleton_self ebar
      rw [hbot] at hm
      exact hebar_ne (congrArg Subtype.val ((Submodule.mem_bot _).mp hm))
    · refine le_antisymm hle fun x hx ↦ ?_
      have hm : (⟨x, hx⟩ : T) ∈ sub := htop ▸ Submodule.mem_top
      exact hm
  exact ⟨ebar, hebar_T, hebar_ne, hebar_idem, hspan_eq⟩

private theorem exists_idempotent_lift_of_filtration {R : Type u} [Ring R]
    {N0 : ℕ} {I : ℕ → Ideal R}
    (hI0 : I 0 = Ring.jacobson R) (hIN0 : I N0 = ⊥)
    (hI_le : ∀ k : ℕ, I k ≤ Ring.jacobson R)
    (hI_mul : ∀ (k : ℕ) {j x : R}, j ∈ Ring.jacobson R → x ∈ I k → j * x ∈ I (k + 1))
    (L : Ideal R) {a : R} (haL : a ∈ L) (haJ : a - a * a ∈ Ring.jacobson R) :
    ∃ e ∈ L, e * e = e ∧ e - a ∈ Ring.jacobson R := by
  let J : Ideal R := Ring.jacobson R
  let step : R → R := fun x ↦ x + (x + x - 1) * (x - x * x)
  have hstep_prop : ∀ (k : ℕ) (x : R), x ∈ L → x - a ∈ J → x - x * x ∈ I k →
      step x ∈ L ∧ step x - a ∈ J ∧ step x - step x * step x ∈ I (k + 1) := by
    intro k x hxL hxa hxIk
    let d : R := x - x * x
    let c : R := x + x - 1
    have hd_L : d ∈ L := L.sub_mem hxL (L.smul_mem x hxL)
    have hy_L : step x ∈ L := L.add_mem hxL (L.smul_mem c hd_L)
    have hd_J : d ∈ J := hI_le k hxIk
    have hya_J : step x - a ∈ J := by
      have heq : step x - a = c * d + (x - a) := by
        dsimp only [step, c, d]
        abel
      rw [heq]
      exact J.add_mem (J.smul_mem c hd_J) hxa
    have hdd : d * d ∈ I (k + 1) := hI_mul k hd_J hxIk
    have hxd : d * x = x * d := by
      dsimp only [d]
      rw [sub_mul, mul_sub, mul_assoc]
    have hcd : d * c = c * d := by
      calc d * c = d * (x + x - 1) := rfl
        _ = d * x + d * x - d := by rw [mul_sub, mul_add, mul_one]
        _ = x * d + x * d - d := by rw [hxd]
        _ = (x + x - 1) * d := by rw [sub_mul, add_mul, one_mul]
    have hx2 : x * x = x - d := (sub_sub_self x (x * x)).symm
    have hxc : x * c = x - (d + d) := by
      dsimp only [c]
      rw [mul_sub, mul_add, mul_one, hx2]
      abel
    have hcx : c * x = x - (d + d) := by
      dsimp only [c]
      rw [sub_mul, add_mul, one_mul, hx2]
      abel
    have hy_idem_eq : step x - step x * step x =
        (d * d + d * d) + (d * d + d * d) - (c * c) * (d * d) := by
      have h1 : x * (c * d) = x * d - (d * d + d * d) := by
        rw [← mul_assoc, hxc, sub_mul, add_mul]
      have h2 : (c * d) * x = x * d - (d * d + d * d) := by
        rw [mul_assoc, hxd, ← mul_assoc, hcx, sub_mul, add_mul]
      have h3 : (c * d) * (c * d) = (c * c) * (d * d) := by
        calc (c * d) * (c * d) = c * (d * c) * d := by simp only [mul_assoc]
          _ = c * (c * d) * d := by rw [hcd]
          _ = (c * c) * (d * d) := by simp only [mul_assoc]
      have hcd_exp : c * d = x * d + x * d - d := by
        dsimp only [c]
        rw [sub_mul, add_mul, one_mul]
      change (x + c * d) - (x + c * d) * (x + c * d) = _
      rw [add_mul, mul_add, mul_add, hx2, h1, h2, h3, hcd_exp]
      abel
    refine ⟨hy_L, hya_J, ?_⟩
    rw [hy_idem_eq]
    have h2dd := (I (k + 1)).add_mem hdd hdd
    exact (I (k + 1)).sub_mem ((I (k + 1)).add_mem h2dd h2dd)
      ((I (k + 1)).smul_mem (c * c) hdd)
  have hiter : ∀ k : ℕ, ∃ x ∈ L, x - a ∈ J ∧ x - x * x ∈ I k := by
    intro k
    induction k with
    | zero => exact ⟨a, haL, by simp, hI0 ▸ haJ⟩
    | succ m ih =>
      obtain ⟨x, hxL, hxa, hxIk⟩ := ih
      obtain ⟨h1, h2, h3⟩ := hstep_prop m x hxL hxa hxIk
      exact ⟨step x, h1, h2, h3⟩
  obtain ⟨e, heL, hea, heIN0⟩ := hiter N0
  rw [hIN0] at heIN0
  have he_idem : e * e = e := (sub_eq_zero.mp ((Submodule.mem_bot R).mp heIN0)).symm
  exact ⟨e, heL, he_idem, hea⟩

private theorem span_idempotent_equiv_of_quotient_equiv {R : Type u} [Ring R]
    {N0 : ℕ} (hJ_nil : ∀ j ∈ Ring.jacobson R, j ^ (N0 + 1) = 0)
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (heqv : Nonempty
      (LinearMap.range (LinearMap.toSpanSingleton R (R ⧸ Ring.jacobson R)
          (Ideal.Quotient.mk (Ring.jacobson R) e)) ≃ₗ[R]
        LinearMap.range (LinearMap.toSpanSingleton R (R ⧸ Ring.jacobson R)
          (Ideal.Quotient.mk (Ring.jacobson R) f)))) :
    Nonempty (Ideal.span ({e} : Set R) ≃ₗ[R] Ideal.span ({f} : Set R)) := by
  obtain ⟨eqv⟩ := heqv
  let J : Ideal R := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  let Se := LinearMap.range (LinearMap.toSpanSingleton R (R ⧸ J) (π e))
  let Sf := LinearMap.range (LinearMap.toSpanSingleton R (R ⧸ J) (π f))
  let ve : Se := ⟨π e, ⟨1, one_smul R (π e)⟩⟩
  let vf : Sf := ⟨π f, ⟨1, one_smul R (π f)⟩⟩
  have hve_smul : e • ve = ve := Subtype.ext (by
    change π (e * e) = π e
    rw [he])
  have hvf_smul : f • vf = vf := Subtype.ext (by
    change π (f * f) = π f
    rw [hf])
  obtain ⟨r1, hr1⟩ := (eqv ve).property
  obtain ⟨r2, hr2⟩ := (eqv.symm vf).property
  let y : R := e * r1 * f
  let z : R := f * r2 * e
  have hy_f : y * f = y := by
    dsimp only [y]
    rw [mul_assoc, hf]
  have he_y : e * y = y := by
    dsimp only [y]
    rw [← mul_assoc e (e * r1) f, ← mul_assoc e e r1, he]
  have hz_e : z * e = z := by
    dsimp only [z]
    rw [mul_assoc, he]
  have hf_z : f * z = z := by
    dsimp only [z]
    rw [← mul_assoc f (f * r2) e, ← mul_assoc f f r2, hf]
  have heqv_ve : eqv ve = y • vf := by
    apply Subtype.ext
    have h1 : eqv ve = e • eqv ve := by rw [← eqv.map_smul, hve_smul]
    have h2 : (eqv ve).val = π e * (π r1 * π f) := by
      rw [h1]
      change e • (eqv ve).val = _
      rw [← hr1]
      rfl
    change (eqv ve).val = y • π f
    rw [h2]
    change π e * (π r1 * π f) = π (y * f)
    rw [hy_f]
    dsimp only [y]
    simp [map_mul, mul_assoc]
  have heqv_vf : eqv.symm vf = z • ve := by
    apply Subtype.ext
    have h1 : eqv.symm vf = f • eqv.symm vf := by rw [← eqv.symm.map_smul, hvf_smul]
    have h2 : (eqv.symm vf).val = π f * (π r2 * π e) := by
      rw [h1]
      change f • (eqv.symm vf).val = _
      rw [← hr2]
      rfl
    change (eqv.symm vf).val = z • π e
    rw [h2]
    change π f * (π r2 * π e) = π (z * e)
    rw [hz_e]
    dsimp only [z]
    simp [map_mul, mul_assoc]
  have hd1_J : e - y * z ∈ J := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have h1 : ve = (y * z) • ve := by
      calc ve = eqv.symm (eqv ve) := (eqv.symm_apply_apply ve).symm
        _ = eqv.symm (y • vf) := by rw [heqv_ve]
        _ = y • eqv.symm vf := eqv.symm.map_smul y vf
        _ = y • (z • ve) := by rw [heqv_vf]
        _ = (y * z) • ve := (mul_smul y z ve).symm
    have hval : π e = π (y * z * e) := congrArg Subtype.val h1
    rw [mul_assoc, hz_e] at hval
    rw [map_sub, ← hval, sub_self]
  have hd2_J : f - z * y ∈ J := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have h1 : vf = (z * y) • vf := by
      calc vf = eqv (eqv.symm vf) := (eqv.apply_symm_apply vf).symm
        _ = eqv (z • ve) := by rw [heqv_vf]
        _ = z • eqv ve := eqv.map_smul z ve
        _ = z • (y • vf) := by rw [heqv_ve]
        _ = (z * y) • vf := (mul_smul z y vf).symm
    have hval : π f = π (z * y * f) := congrArg Subtype.val h1
    rw [mul_assoc, hy_f] at hval
    rw [map_sub, ← hval, sub_self]
  let d1 : R := e - y * z
  let d2 : R := f - z * y
  have hd1_nil : d1 ^ (N0 + 1) = 0 := hJ_nil d1 hd1_J
  have hd2_nil : d2 ^ (N0 + 1) = 0 := hJ_nil d2 hd2_J
  let u1 : R := ∑ k ∈ Finset.range (N0 + 1), d1 ^ k
  let u2 : R := ∑ k ∈ Finset.range (N0 + 1), d2 ^ k
  have hu1 : (1 - d1) * u1 = 1 := by
    rw [(geom_sum_one_sub d1 (N0 + 1)).1, hd1_nil, sub_zero]
  have hu2 : u2 * (1 - d2) = 1 := by
    rw [(geom_sum_one_sub d2 (N0 + 1)).2, hd2_nil, sub_zero]
  have he_1d1 : e * (1 - d1) = y * z := by
    dsimp only [d1]
    rw [mul_sub, mul_one, mul_sub, he, ← mul_assoc, he_y, sub_sub_self]
  have h1d2_f : (1 - d2) * f = z * y := by
    dsimp only [d2]
    rw [sub_mul, one_mul, sub_mul, hf, mul_assoc, hy_f, sub_sub_self]
  have hyzu1 : (y * z) * u1 = e := by
    rw [← he_1d1, mul_assoc, hu1, mul_one]
  have hu2zy : (u2 * z) * y = f := by
    rw [mul_assoc, ← h1d2_f, ← mul_assoc, hu2, one_mul]
  let Φ : Ideal.span ({e} : Set R) →ₗ[R] Ideal.span ({f} : Set R) :=
    { toFun := fun x ↦ ⟨x.val * y, Ideal.mem_span_singleton'.mpr
        ⟨x.val * e * r1, by
          dsimp only [y]
          simp only [mul_assoc]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_mul a.val b.val y)
      map_smul' := fun r a ↦ Subtype.ext (mul_assoc r a.val y) }
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    apply Subtype.ext
    have hval : a.val * y = b.val * y := congrArg Subtype.val hab
    obtain ⟨ra, hra⟩ := Ideal.mem_span_singleton'.mp a.property
    obtain ⟨rb, hrb⟩ := Ideal.mem_span_singleton'.mp b.property
    have hae : a.val * e = a.val := by rw [← hra, mul_assoc, he]
    have hbe : b.val * e = b.val := by rw [← hrb, mul_assoc, he]
    calc a.val = a.val * e := hae.symm
      _ = a.val * ((y * z) * u1) := by rw [hyzu1]
      _ = (a.val * y) * (z * u1) := by simp only [mul_assoc]
      _ = (b.val * y) * (z * u1) := by rw [hval]
      _ = b.val * ((y * z) * u1) := by simp only [mul_assoc]
      _ = b.val * e := by rw [hyzu1]
      _ = b.val := hbe
  have hΦ_surj : Function.Surjective Φ := by
    intro w
    obtain ⟨rw, hrw⟩ := Ideal.mem_span_singleton'.mp w.property
    have hwf : w.val * f = w.val := by rw [← hrw, mul_assoc, hf]
    have hx_mem : w.val * (u2 * z) ∈ Ideal.span ({e} : Set R) :=
      Ideal.mem_span_singleton'.mpr ⟨w.val * u2 * f * r2, by
        dsimp only [z]
        simp only [mul_assoc]⟩
    refine ⟨⟨w.val * (u2 * z), hx_mem⟩, Subtype.ext ?_⟩
    change (w.val * (u2 * z)) * y = w.val
    rw [mul_assoc, hu2zy, hwf]
  exact ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

private theorem isSimpleModule_restrictScalars_span_idempotent {R : Type u} [Ring R]
    {ebar : R ⧸ Ring.jacobson R}
    (hT : IsSimpleModule (R ⧸ Ring.jacobson R)
      (Ideal.span ({ebar} : Set (R ⧸ Ring.jacobson R)))) :
    IsSimpleModule R
      (LinearMap.range (LinearMap.toSpanSingleton R (R ⧸ Ring.jacobson R) ebar)) := by
  let B := R ⧸ Ring.jacobson R
  let π : R →+* B := Ideal.Quotient.mk (Ring.jacobson R)
  let T : Ideal B := Ideal.span ({ebar} : Set B)
  let S : Submodule R B := LinearMap.range (LinearMap.toSpanSingleton R B ebar)
  have hcar : ∀ x : B, x ∈ S ↔ x ∈ T := fun x ↦ by
    simp only [S, T, LinearMap.mem_range, LinearMap.toSpanSingleton_apply,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨π r, rfl⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨r, rfl⟩
  have : Nontrivial S := by
    have : Nontrivial T := hT.nontrivial
    obtain ⟨⟨x, hxT⟩, hx0⟩ := exists_ne (0 : T)
    exact ⟨⟨0, ⟨x, (hcar x).mpr hxT⟩, fun h ↦ hx0 (Subtype.ext (congrArg Subtype.val h).symm)⟩⟩
  rw [isSimpleModule_iff]
  refine ⟨fun U ↦ ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨u0, hu0U, hu0_ne⟩ := (Submodule.ne_bot_iff _).mp hU
    let Ubar : Submodule B T :=
      { carrier := {t : T | (⟨t.val, (hcar t.val).mpr t.property⟩ : S) ∈ U}
        add_mem' := fun {a b} ha hb ↦ U.add_mem ha hb
        zero_mem' := U.zero_mem
        smul_mem' := fun b {a} ha ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
          exact U.smul_mem r ha }
    have hUbar_ne : Ubar ≠ ⊥ := fun hbot ↦ by
      have hm : (⟨u0.val, (hcar u0.val).mp u0.property⟩ : T) ∈ Ubar := hu0U
      rw [hbot] at hm
      have hm0 : (⟨u0.val, (hcar u0.val).mp u0.property⟩ : T) = 0 := (Submodule.mem_bot B).mp hm
      have hv0 : u0.val = 0 := congrArg Subtype.val hm0
      exact hu0_ne (Subtype.ext hv0)
    have hUbar_top : Ubar = ⊤ := (eq_bot_or_eq_top Ubar).resolve_left hUbar_ne
    have hm : (⟨x.val, (hcar x.val).mp x.property⟩ : T) ∈ Ubar := hUbar_top ▸ Submodule.mem_top
    exact hm

private theorem fg_socle_of_isLeftCEPRing {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) :
    (TauCeti.socle R R).FG := by
  classical
  let J : Ideal R := Ring.jacobson R
  let B : Type u := R ⧸ J
  let π : R →+* B := Ideal.Quotient.mk J
  have : PaperLib.Module.IsSemiartinian R R := isSemiartinian_of_isLeftCEPRing hCEP
  have : PaperLib.Module.IsSemiartinian R B :=
    PaperLib.Module.isSemiartinian_of_isSemiartinian_ring
  have : PaperLib.Module.IsSemiartinian B B :=
    (PaperLib.Module.isSemiartinian_iff_of_surjective π Ideal.Quotient.mk_surjective
      (fun _ _ ↦ rfl)).mp inferInstance
  obtain ⟨N0, I_fil, hI0, hIN0, hI_le, hI_mul, hJ_nil⟩ :=
    exists_jacobson_filtration_and_nilpotent hCEP
  obtain ⟨m, M, hM_max, hM_inj, hM_all⟩ :=
    exists_finite_simple_representatives_of_isLeftCEPRing hCEP
  have hex_rep : ∀ i : Fin m, ∃ e : R,
      e * e = e ∧
      IsSimpleModule B (Ideal.span ({π e} : Set B)) ∧
      Nonempty ((R ⧸ M i) ≃ₗ[R] TauCeti.socle R (Ideal.span ({e} : Set R))) := fun i ↦ by
    have : (M i).IsMaximal := hM_max i
    have : IsSimpleModule R (R ⧸ M i) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨M i, hM_max i, ⟨Submodule.quotEquivOfEq _ _ rfl⟩⟩
    obtain ⟨L, u, hu_L, hu_notJ, hK_ess, ⟨eqv_socL⟩⟩ :=
      exists_ideal_not_le_jacobson_and_socle_equiv_of_isMaximal hCEP (M i)
    let K : Submodule R L := TauCeti.socle R L
    have hK_simple : IsSimpleModule R K := IsSimpleModule.congr eqv_socL.symm
    let Ibar : Ideal B := Ideal.span ({π u} : Set B)
    have hIbar_ne : Ibar ≠ ⊥ := fun hbot ↦ hu_notJ <|
      (Ideal.Quotient.eq_zero_iff_mem).mp
        ((Submodule.mem_bot B).mp (hbot ▸ Ideal.mem_span_singleton_self (π u)))
    have : PaperLib.Module.IsSemiartinian B Ibar :=
      PaperLib.Module.IsSemiartinian.of_injective Ibar.subtype Ibar.subtype_injective
    have : Nontrivial Ibar := Submodule.nontrivial_iff_ne_bot.mpr hIbar_ne
    have hsoc_Ibar : TauCeti.socle B Ibar ≠ ⊥ := by
      exact PaperLib.Module.IsSemiartinian.socle_ne_bot_of_nontrivial (R := B) (M := Ibar)
    have hex_T0 : ∃ T0 : Submodule B Ibar, IsSimpleModule B T0 := by
      by_contra hno
      push Not at hno
      exact hsoc_Ibar (TauCeti.socle_eq_bot_iff.mpr hno)
    obtain ⟨T0, hT0⟩ := hex_T0
    have : IsSimpleModule B T0 := hT0
    let T : Ideal B := T0.map Ibar.subtype
    have : IsSimpleModule B T :=
      IsSimpleModule.congr (T0.equivMapOfInjective Ibar.subtype Ibar.subtype_injective).symm
    obtain ⟨ebar, hebar_T, hebar_ne, hebar_idem, hspan_ebar⟩ :=
      exists_idempotent_of_isSimpleModule_quotient_jacobson T
    have hebar_Ibar : ebar ∈ Ibar := by
      rcases hebar_T with ⟨t, _, rfl⟩
      exact t.property
    obtain ⟨qbar, hqbar⟩ := Ideal.mem_span_singleton'.mp hebar_Ibar
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective qbar
    let a : R := q * u
    have ha_L : a ∈ L := L.smul_mem q hu_L
    have hπa : π a = ebar := by
      dsimp only [a]
      rw [map_mul, hqbar]
    have ha_J : a - a * a ∈ J := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change π a - π (a * a) = 0
      rw [map_mul π a a, hπa, hebar_idem, sub_self]
    obtain ⟨e, he_L, he_idem, hea_J⟩ :=
      exists_idempotent_lift_of_filtration hI0 hIN0 hI_le hI_mul L ha_L ha_J
    have hπe : π e = ebar := by
      have h0 : π (e - a) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hea_J
      rw [map_sub, hπa] at h0
      exact sub_eq_zero.mp h0
    have he_ne : e ≠ 0 := fun h0 ↦ hebar_ne (by rw [← hπe, h0, map_zero])
    have hL_eq : L = Ideal.span ({e} : Set R) := by
      have hle : Ideal.span ({e} : Set R) ≤ L :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_L)
      let E1 : Submodule R L := Submodule.comap L.subtype (Ideal.span ({e} : Set R))
      let E2 : Submodule R L := Submodule.comap L.subtype (Ideal.span ({1 - e} : Set R))
      have hE1_ne : E1 ≠ ⊥ := fun hbot ↦ by
        have hm : (⟨e, he_L⟩ : L) ∈ E1 := Ideal.mem_span_singleton_self e
        rw [hbot] at hm
        exact he_ne (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
      have hE12_bot : E1 ⊓ E2 = ⊥ := by
        refine le_bot_iff.mp ?_
        rintro x ⟨hx1, hx2⟩
        change x.val ∈ Ideal.span ({e} : Set R) at hx1
        change x.val ∈ Ideal.span ({1 - e} : Set R) at hx2
        obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.mp hx1
        obtain ⟨r2, hr2⟩ := Ideal.mem_span_singleton'.mp hx2
        have hxe : x.val * e = x.val := by rw [← hr1, mul_assoc, he_idem]
        have hx0 : x.val * e = 0 := by
          rw [← hr2, mul_assoc, sub_mul, one_mul, he_idem, sub_self, mul_zero]
        exact (Submodule.mem_bot R).mpr (Subtype.ext (hxe.symm.trans hx0))
      have hKE1_ne : K ⊓ E1 ≠ ⊥ := fun h0 ↦ hE1_ne ((TauCeti.isEssential_iff.mp hK_ess) E1 h0)
      have hK_le_E1 : K ≤ E1 := by
        have : IsSimpleModule R K := hK_simple
        let subK : Submodule R K := Submodule.comap K.subtype E1
        rcases eq_bot_or_eq_top subK with hbot | htop
        · exfalso
          obtain ⟨y, ⟨hyK, hyE1⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp hKE1_ne
          have hm : (⟨y, hyK⟩ : K) ∈ subK := hyE1
          rw [hbot] at hm
          exact hy0 (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
        · intro y hyK
          have hm : (⟨y, hyK⟩ : K) ∈ subK := htop ▸ Submodule.mem_top
          exact hm
      have hKE2_bot : K ⊓ E2 = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_right E2 hK_le_E1).trans hE12_bot.le)
      have hE2_bot : E2 = ⊥ := (TauCeti.isEssential_iff.mp hK_ess) E2 hKE2_bot
      refine le_antisymm ?_ hle
      intro x hxL
      have hx_sub_L : x - x * e ∈ L := L.sub_mem hxL (L.smul_mem x he_L)
      have hx_sub_E2 : (⟨x - x * e, hx_sub_L⟩ : L) ∈ E2 := by
        change x - x * e ∈ Ideal.span ({1 - e} : Set R)
        exact Ideal.mem_span_singleton'.mpr ⟨x, by rw [mul_sub, mul_one]⟩
      rw [hE2_bot] at hx_sub_E2
      have hxe_eq : x = x * e :=
        sub_eq_zero.mp (congrArg Subtype.val ((Submodule.mem_bot R).mp hx_sub_E2))
      exact Ideal.mem_span_singleton'.mpr ⟨x, hxe_eq.symm⟩
    refine ⟨e, he_idem, ?_, ⟨eqv_socL.trans (TauCeti.socleEquiv (LinearEquiv.ofEq _ _ hL_eq))⟩⟩
    rw [hπe, hspan_ebar]
    exact ‹IsSimpleModule B T›
  choose e he_idem he_simple he_soc using hex_rep
  let S_bar : Fin m → Submodule R B := fun i ↦
    LinearMap.range (LinearMap.toSpanSingleton R B (π (e i)))
  have hSbar_simple : ∀ i : Fin m, IsSimpleModule R (S_bar i) := fun i ↦
    isSimpleModule_restrictScalars_span_idempotent (he_simple i)
  have hex_σ : ∀ i : Fin m, ∃ j : Fin m, Nonempty (S_bar i ≃ₗ[R] (R ⧸ M j)) := fun i ↦ by
    obtain ⟨N, hN_max, ⟨eqvN⟩⟩ :=
      (isSimpleModule_iff_quot_maximal (R := R) (M := S_bar i)).mp (hSbar_simple i)
    obtain ⟨j, ⟨eqvNM⟩⟩ := hM_all N hN_max
    exact ⟨j, ⟨eqvN.trans eqvNM⟩⟩
  choose σ hσ using hex_σ
  have hσ_inj : Function.Injective σ := fun i₁ i₂ h ↦ by
    obtain ⟨eqv1⟩ := hσ i₁
    obtain ⟨eqv2⟩ := hσ i₂
    rw [h] at eqv1
    obtain ⟨eqvL⟩ := span_idempotent_equiv_of_quotient_equiv hJ_nil (he_idem i₁) (he_idem i₂)
      ⟨eqv1.trans eqv2.symm⟩
    obtain ⟨es1⟩ := he_soc i₁
    obtain ⟨es2⟩ := he_soc i₂
    exact hM_inj i₁ i₂ ⟨(es1.trans (TauCeti.socleEquiv eqvL)).trans es2.symm⟩
  have hσ_surj : Function.Surjective σ := Finite.surjective_of_injective hσ_inj
  have hsocB_top : TauCeti.socle B B = ⊤ := by
    by_contra hne_top
    obtain ⟨Mbar, hMbar_max, hle_Mbar⟩ := Ideal.exists_le_maximal _ hne_top
    let M_pull : Ideal R :=
      { carrier := {r : R | π r ∈ Mbar}
        add_mem' := fun {a b} ha hb ↦ by
          change π (a + b) ∈ Mbar
          rw [map_add]
          exact Mbar.add_mem ha hb
        zero_mem' := by
          change π 0 ∈ Mbar
          rw [map_zero]
          exact Mbar.zero_mem
        smul_mem' := fun a {b} hb ↦ by
          change π (a * b) ∈ Mbar
          rw [map_mul]
          exact Mbar.smul_mem (π a) hb }
    have hMpull_max : M_pull.IsMaximal := by
      rw [Ideal.isMaximal_def]
      refine ⟨fun htop ↦ hMbar_max.ne_top (eq_top_iff.mpr fun q _ ↦ ?_), fun L hML ↦ ?_⟩
      · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact (htop ▸ Submodule.mem_top : r ∈ M_pull)
      · obtain ⟨x, hxL, hxM⟩ := exists_mem_notMem_of_lt hML
        let Lbar : Ideal B :=
          { carrier := {q : B | ∃ r ∈ L, π r = q}
            add_mem' := by
              rintro _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
              exact ⟨a + c, L.add_mem ha hc, map_add π a c⟩
            zero_mem' := ⟨0, L.zero_mem, map_zero π⟩
            smul_mem' := by
              rintro q _ ⟨c, hc, rfl⟩
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
              exact ⟨a * c, L.smul_mem a hc, map_mul π a c⟩ }
        have hMLbar : Mbar < Lbar := lt_of_le_of_ne
          (fun q hq ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            exact ⟨r, hML.le hq, rfl⟩)
          (fun heq ↦ hxM <| by
            have hmem : π x ∈ Lbar := ⟨x, hxL, rfl⟩
            rwa [← heq] at hmem)
        have hLbar_top : Lbar = ⊤ := by
          by_contra hLne
          exact ne_of_lt hMLbar (hMbar_max.eq_of_le hLne hMLbar.le)
        obtain ⟨r, hrL, hr1⟩ := (hLbar_top ▸ Submodule.mem_top : (1 : B) ∈ Lbar)
        have hsubJ : 1 - r ∈ J :=
          (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, map_one, hr1, sub_self])
        have hJM : J ≤ M_pull := fun j hj ↦ by
          change π j ∈ Mbar
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hj]
          exact Mbar.zero_mem
        have h1L : (1 : R) ∈ L := by
          have := L.add_mem (hML.le (hJM hsubJ)) hrL
          simpa using this
        exact Ideal.eq_top_of_isUnit_mem L h1L isUnit_one
    obtain ⟨j, ⟨eqv_pull⟩⟩ := hM_all M_pull hMpull_max
    obtain ⟨i, rfl⟩ := hσ_surj j
    obtain ⟨eqv_i⟩ := hσ i
    let eqv_Si : S_bar i ≃ₗ[R] (R ⧸ M_pull) := eqv_i.trans eqv_pull.symm
    let v_i : S_bar i := ⟨π (e i), ⟨1, one_smul R (π (e i))⟩⟩
    have hvi_ne : v_i ≠ 0 := fun h0 ↦ by
      have : IsSimpleModule B (Ideal.span ({π (e i)} : Set B)) := he_simple i
      have hv0 : π (e i) = 0 := congrArg Subtype.val h0
      have hbot : Ideal.span ({π (e i)} : Set B) = ⊥ := by
        rw [hv0, Ideal.span_singleton_eq_bot]
      exact (Ideal.span ({π (e i)} : Set B)).nontrivial_iff_ne_bot.mp
        ‹IsSimpleModule B _›.nontrivial hbot
    obtain ⟨r0, hr0⟩ := Submodule.Quotient.mk_surjective M_pull (eqv_Si v_i)
    have hr0_notM : π r0 ∉ Mbar := fun hM ↦ by
      have hmk0 : (Submodule.Quotient.mk r0 : R ⧸ M_pull) = 0 :=
        (Submodule.Quotient.mk_eq_zero M_pull).mpr hM
      exact hvi_ne (eqv_Si.injective (hr0.symm.trans (hmk0.trans eqv_Si.map_zero.symm)))
    have hvi_smul : e i • v_i = v_i := Subtype.ext (by
      change π (e i * e i) = π (e i)
      rw [he_idem i])
    have hsub_M : e i * r0 - r0 ∈ M_pull := by
      apply (Submodule.Quotient.mk_eq_zero M_pull).mp
      rw [Submodule.Quotient.mk_sub, ← smul_eq_mul, Submodule.Quotient.mk_smul, hr0,
        ← eqv_Si.map_smul, hvi_smul, sub_self]
    have he_socB : π (e i) ∈ TauCeti.socle B B :=
      TauCeti.le_socle (he_simple i) (Ideal.mem_span_singleton_self _)
    have her0_Mbar : π (e i) * π r0 ∈ Mbar :=
      hle_Mbar (socle_mul_right_mem he_socB (π r0))
    have hdiff_Mbar : π (e i) * π r0 - π r0 ∈ Mbar := by
      have hm : π (e i * r0 - r0) ∈ Mbar := hsub_M
      simpa [map_sub, map_mul] using hm
    exact hr0_notM (by simpa using Mbar.sub_mem her0_Mbar hdiff_Mbar)
  have h1_soc : (1 : B) ∈ sSup {T : Ideal B | IsSimpleModule B T} := by
    rw [← TauCeti.socle_eq_sSup, hsocB_top]
    exact Submodule.mem_top
  rw [sSup_eq_iSup', Submodule.mem_iSup_iff_exists_finset] at h1_soc
  obtain ⟨F_T, hF_T⟩ := h1_soc
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hF_T
  obtain ⟨μ_T, hμ_sum⟩ := hF_T
  let k : ℕ := F_T.card
  let eqvF : Fin k ≃ F_T := (F_T.equivFin).symm
  have hex_g : ∀ t : Fin k, ∃ (g r_t : R),
      g * g = g ∧
      IsSimpleModule B (Ideal.span ({π g} : Set B)) ∧
      π (r_t * g) = (μ_T (eqvF t)).val := fun t ↦ by
    let T_t : Ideal B := (eqvF t).val.val
    have hTt_simple : IsSimpleModule B T_t := (eqvF t).val.property
    obtain ⟨gbar, _, _, hgbar_idem, hspan_gbar⟩ :=
      exists_idempotent_of_isSimpleModule_quotient_jacobson T_t
    obtain ⟨g0, hg0⟩ := Ideal.Quotient.mk_surjective gbar
    have hg0_J : g0 - g0 * g0 ∈ J := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change π g0 - π (g0 * g0) = 0
      rw [map_mul π g0 g0, hg0, hgbar_idem, sub_self]
    obtain ⟨g, _, hg_idem, hgg0_J⟩ :=
      exists_idempotent_lift_of_filtration hI0 hIN0 hI_le hI_mul ⊤ Submodule.mem_top hg0_J
    have hπg : π g = gbar := by
      have h0 : π (g - g0) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hgg0_J
      rw [map_sub, hg0] at h0
      exact sub_eq_zero.mp h0
    have hmem_Tt : (μ_T (eqvF t)).val ∈ Ideal.span ({π g} : Set B) := by
      rw [hπg, hspan_gbar]
      exact (μ_T (eqvF t)).property
    obtain ⟨qbar, hqbar⟩ := Ideal.mem_span_singleton'.mp hmem_Tt
    obtain ⟨r_t, rfl⟩ := Ideal.Quotient.mk_surjective qbar
    refine ⟨g, r_t, hg_idem, ?_, ?_⟩
    · rw [hπg, hspan_gbar]
      exact hTt_simple
    · rw [map_mul]
      exact hqbar
  choose g r_t hg_idem hg_simple hrg_eq using hex_g
  have hsum_B : π (∑ t : Fin k, r_t t * g t) = 1 := by
    rw [map_sum]
    simp_rw [hrg_eq]
    rw [← hμ_sum, ← F_T.sum_attach]
    exact Equiv.sum_comp eqvF fun x ↦ (μ_T x).val
  let j0 : R := 1 - ∑ t : Fin k, r_t t * g t
  have hj0_J : j0 ∈ J := (Ideal.Quotient.eq_zero_iff_mem).mp (by
    dsimp only [j0]
    rw [map_sub, map_one, hsum_B, sub_self])
  have hj0_nil : j0 ^ (N0 + 1) = 0 := hJ_nil j0 hj0_J
  let u0 : R := ∑ c ∈ Finset.range (N0 + 1), j0 ^ c
  have hu0_mul : u0 * (1 - j0) = 1 := by
    rw [(geom_sum_one_sub j0 (N0 + 1)).2, hj0_nil, sub_zero]
  have h1_sum : (1 : R) = ∑ t : Fin k, (u0 * r_t t) * g t := by
    have h1j0 : 1 - j0 = ∑ t : Fin k, r_t t * g t := sub_sub_self 1 _
    calc (1 : R) = u0 * (1 - j0) := hu0_mul.symm
      _ = u0 * ∑ t : Fin k, r_t t * g t := by rw [h1j0]
      _ = ∑ t : Fin k, u0 * (r_t t * g t) := Finset.mul_sum _ _ _
      _ = ∑ t : Fin k, (u0 * r_t t) * g t := by simp only [mul_assoc]
  have hex_z : ∀ t : Fin k, ∃ z ∈ TauCeti.socle R R,
      ∀ y ∈ TauCeti.socle R R, y ∈ Ideal.span ({g t} : Set R) → ∃ c : R, y = c * z := fun t ↦ by
    have hSg_simple : IsSimpleModule R
        (LinearMap.range (LinearMap.toSpanSingleton R B (π (g t)))) :=
      isSimpleModule_restrictScalars_span_idempotent (hg_simple t)
    obtain ⟨N, hN_max, ⟨eqvN⟩⟩ :=
      (isSimpleModule_iff_quot_maximal (R := R) (M := _)).mp hSg_simple
    obtain ⟨j, ⟨eqvNM⟩⟩ := hM_all N hN_max
    obtain ⟨i, rfl⟩ := hσ_surj j
    obtain ⟨eqv_i⟩ := hσ i
    obtain ⟨eqv_span⟩ := span_idempotent_equiv_of_quotient_equiv hJ_nil (hg_idem t) (he_idem i)
      ⟨(eqvN.trans eqvNM).trans eqv_i.symm⟩
    obtain ⟨es_i⟩ := he_soc i
    let Nt : Ideal R := Ideal.span ({g t} : Set R)
    let eqv_soc_t : (R ⧸ M i) ≃ₗ[R] TauCeti.socle R Nt :=
      es_i.trans (TauCeti.socleEquiv eqv_span.symm)
    let gen : TauCeti.socle R Nt := eqv_soc_t (Submodule.Quotient.mk 1)
    have hgen_socR : gen.val.val ∈ TauCeti.socle R R := by
      have hm : gen.val ∈ (TauCeti.socle R R).comap Nt.subtype := by
        rw [TauCeti.comap_subtype_socle]
        exact gen.property
      exact hm
    refine ⟨gen.val.val, hgen_socR, fun y hySoc hyNt ↦ ?_⟩
    have hy_socNt : (⟨y, hyNt⟩ : Nt) ∈ TauCeti.socle R Nt := by
      rw [← TauCeti.comap_subtype_socle]
      exact hySoc
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (M i)
      (eqv_soc_t.symm ⟨⟨y, hyNt⟩, hy_socNt⟩)
    refine ⟨c, ?_⟩
    have h1 : eqv_soc_t (Submodule.Quotient.mk c) = ⟨⟨y, hyNt⟩, hy_socNt⟩ := by
      rw [hc, eqv_soc_t.apply_symm_apply]
    have h2 : eqv_soc_t (Submodule.Quotient.mk c) = c • gen := by
      have hmk : (Submodule.Quotient.mk c : R ⧸ M i) = c • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hmk, eqv_soc_t.map_smul]
    exact congrArg (fun u : TauCeti.socle R Nt ↦ u.val.val) (h1.symm.trans h2)
  choose z hz_soc hz_gen using hex_z
  refine ⟨Finset.univ.image z, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact hz_soc t
  · intro s hs
    have hs_eq : s = ∑ t : Fin k, ((s * (u0 * r_t t)) * g t) := by
      calc s = s * 1 := (mul_one s).symm
        _ = s * ∑ t : Fin k, (u0 * r_t t) * g t := congrArg (s * ·) h1_sum
        _ = ∑ t : Fin k, s * ((u0 * r_t t) * g t) := Finset.mul_sum _ _ _
        _ = ∑ t : Fin k, (s * (u0 * r_t t)) * g t := by simp only [mul_assoc]
    rw [hs_eq]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    have hy_soc : (s * (u0 * r_t t)) * g t ∈ TauCeti.socle R R :=
      socle_mul_right_mem (socle_mul_right_mem hs _) (g t)
    have hy_Nt : (s * (u0 * r_t t)) * g t ∈ Ideal.span ({g t} : Set R) :=
      Ideal.mem_span_singleton'.mpr ⟨s * (u0 * r_t t), rfl⟩
    obtain ⟨c, hc⟩ := hz_gen t _ hy_soc hy_Nt
    rw [hc]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Finset.mem_image_of_mem z (Finset.mem_univ t)))

/-- **Jain–López-Permouth and Gómez Pardo–Guil Asensio Theorem.** Every left CEP ring is left
Artinian.

Literature citation:
* S. K. Jain and S. R. López-Permouth, *Rings whose cyclics are essentially embeddable in
  projective modules*, Journal of Algebra 128(1) (1990), 257–269, Theorem 5.
* J. L. Gómez Pardo and P. A. Guil Asensio, *Essential embedding of cyclic modules in projectives*,
  Transactions of the American Mathematical Society 349(11) (1997), 4343–4353, Theorem 3.7. -/
theorem isArtinianRing_of_isLeftCEPRing (R : Type u) [Ring R] (h : IsLeftCEPRing R) :
    IsArtinianRing R := by
  have : PaperLib.Module.IsSemiartinian R R := isSemiartinian_of_isLeftCEPRing h
  exact isArtinianRing_of_isLeftCEPRing_of_fg_isEssential_socle h
    (fg_socle_of_isLeftCEPRing h) PaperLib.Module.IsSemiartinian.isEssential_socle

/-- Every right CEP ring is right Artinian (opposite-ring corollary of
`Ring.isArtinianRing_of_isLeftCEPRing`). -/
theorem isArtinianRing_op_of_isRightCEPRing (R : Type u) [Ring R] (h : IsRightCEPRing R) :
    IsArtinianRing Rᵐᵒᵖ :=
  isArtinianRing_of_isLeftCEPRing Rᵐᵒᵖ ((isRightCEPRing_iff_isLeftCEPRing_mulOpposite R).mp h)

/-- `ZMod 4` is a nontrivial, non-semisimple left CEP ring and is left Artinian. -/
theorem isArtinianRing_and_isLeftCEPRing_zmod_four :
    Nontrivial (ZMod 4) ∧ IsLeftCEPRing (ZMod 4) ∧ IsArtinianRing (ZMod 4) :=
  ⟨@ZMod.nontrivial 4 ⟨by norm_num⟩, isLeftCEPRing_zmod_four, inferInstance⟩

/-- `ZMod 4` is a nontrivial right CEP ring and is right Artinian. -/
theorem isArtinianRing_op_and_isRightCEPRing_zmod_four :
    Nontrivial (ZMod 4) ∧ IsRightCEPRing (ZMod 4) ∧ IsArtinianRing (ZMod 4)ᵐᵒᵖ := by
  have hRight : IsRightCEPRing (ZMod 4) := by
    rw [isRightCEPRing_iff_isLeftCEPRing_mulOpposite]
    exact (RingEquiv.isLeftCEPRing_iff
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := MulOpposite.unop_op
        right_inv := MulOpposite.op_unop
        map_mul' := fun a b ↦ MulOpposite.unop_injective (mul_comm a b)
        map_add' := fun _ _ ↦ rfl }).mp isLeftCEPRing_zmod_four
  exact ⟨@ZMod.nontrivial 4 ⟨by norm_num⟩, hRight,
    isArtinianRing_op_of_isRightCEPRing (ZMod 4) hRight⟩

/-- `ℤ` is neither a left CEP ring nor left Artinian. -/
theorem not_isLeftCEPRing_and_not_isArtinianRing_int :
    ¬ IsLeftCEPRing ℤ ∧ ¬ IsArtinianRing ℤ := by
  refine ⟨not_isLeftCEPRing_int, fun hArt ↦ ?_⟩
  have hwf : WellFounded ((· < ·) : Ideal ℤ → Ideal ℤ → Prop) :=
    isArtinianRing_iff.mp hArt
  have hno :=
    (wellFounded_iff_isEmpty_descending_chain (r := (· < · : Ideal ℤ → Ideal ℤ → Prop))).mp hwf
  refine hno.elim ⟨fun n ↦ Ideal.span {(2 : ℤ) ^ (n + 1)}, fun n ↦ ?_⟩
  change Ideal.span {(2 : ℤ) ^ (n + 2)} < Ideal.span {(2 : ℤ) ^ (n + 1)}
  refine lt_of_le_of_ne ?_ ?_
  · rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow (2 : ℤ) (Nat.le_succ (n + 1))
  · intro heq
    have hmem : (2 : ℤ) ^ (n + 1) ∈ Ideal.span {(2 : ℤ) ^ (n + 2)} := by
      rw [heq]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    have hpow : (2 : ℤ) ^ (n + 2) ∣ (2 : ℤ) ^ (n + 1) := ⟨k, by linarith⟩
    have hnat : 2 ^ (n + 2) ∣ 2 ^ (n + 1) := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpow
    have hle : 2 ^ (n + 2) ≤ 2 ^ (n + 1) := Nat.le_of_dvd (by positivity) hnat
    have hba : n + 2 ≤ n + 1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
    omega

/-- `TrivSqZeroExt ℚ (ℚ × ℚ)` is left Artinian yet is not a left CEP ring, showing that the
converse of `Ring.isArtinianRing_of_isLeftCEPRing` does not hold. -/
theorem isArtinianRing_and_not_isLeftCEPRing_trivSqZeroExt_rat_prod :
    IsArtinianRing (TrivSqZeroExt ℚ (ℚ × ℚ)) ∧ ¬ IsLeftCEPRing (TrivSqZeroExt ℚ (ℚ × ℚ)) :=
  ⟨IsArtinianRing.of_finite ℚ (TrivSqZeroExt ℚ (ℚ × ℚ)),
    not_isLeftCEPRing_trivSqZeroExt_rat_prod⟩

end Ring

end
