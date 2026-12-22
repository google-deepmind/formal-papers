module

public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sofic Approximation Sequences for Countable Groups

This module defines bundled countable-index sofic approximation sequences `Group.SoficApproxSeq`,
establishes their basic asymptotic Hamming-distance and trace properties, proves equivalence with
the intrinsic finitary definition `Group.IsSofic` for countable groups, and provides concrete
positive and negative witnesses on `Multiplicative ℤ`.

## Main declarations

- `Group.SoficApproxSeq`: bundled sequence of finite permutation approximations `deg : ℕ → ℕ` and
  `map i : G → Equiv.Perm (Fin (deg i))` with asymptotic multiplicativity, asymptotic freeness,
  and diverging degrees.
- `Group.SoficApproxSeq.eventually_deg_pos`, `Group.SoficApproxSeq.tendsto_normHammingDist_mul`,
  `Group.SoficApproxSeq.tendsto_normHammingDist_one`,
  `Group.SoficApproxSeq.tendsto_permTrace_ne_one`: asymptotic degree positivity, Hamming-distance
  multiplicativity and unitality, and trace vanishing on non-identity elements.
- `Group.SoficApproxSeq.isSofic`, `Group.IsSofic.exists_soficApproxSeq`,
  `Group.isSofic_iff_nonempty_soficApproxSeq`: equivalence between `Group.IsSofic` and
  `Nonempty (Group.SoficApproxSeq G)` for countable groups.
- `Group.intSoficApproxSeq`, `Group.intSoficApproxSeq_deg`, `Group.intSoficApproxSeq_map`,
  `Group.not_tendsto_free_const_one`, `Group.not_isFree_const_int_soficApprox`:
  translation-mod-`(i + 1)` sofic approximation sequence for `Multiplicative ℤ` and failure of
  asymptotic freeness for the constant identity sequence.

## References

* Xianqiang Li, Zhuowei Liu, *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric
  Variational Formula*, arXiv:2607.21376 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-- A *sofic approximation sequence* for a group `G` consists of degrees `deg : ℕ → ℕ` diverging
to infinity and maps `map i : G → Equiv.Perm (Fin (deg i))` that are asymptotically multiplicative
and asymptotically free. -/
structure SoficApproxSeq (G : Type*) [Group G] where
  /-- Degree `deg i` of the `i`-th finite permutation space `Fin (deg i)`. -/
  deg : ℕ → ℕ
  /-- Approximating map `G → Equiv.Perm (Fin (deg i))` at stage `i`. -/
  map : ∀ i : ℕ, G → Equiv.Perm (Fin (deg i))
  /-- Asymptotic multiplicativity: the fraction of points `v` where
  `map i s (map i t v) = map i (s * t) v` converges to `1`. -/
  tendsto_mul : ∀ s t : G,
    Filter.Tendsto
      (fun i : ℕ ↦ ((Finset.univ.filter fun v : Fin (deg i) ↦
        map i s (map i t v) = map i (s * t) v).card : ℝ) / (deg i : ℝ))
      Filter.atTop (nhds 1)
  /-- Asymptotic freeness: for `s ≠ t`, the fraction of coincidence points `v` where
  `map i s v = map i t v` converges to `0`. -/
  tendsto_free : ∀ ⦃s t : G⦄, s ≠ t →
    Filter.Tendsto
      (fun i : ℕ ↦ ((Finset.univ.filter fun v : Fin (deg i) ↦
        map i s v = map i t v).card : ℝ) / (deg i : ℝ))
      Filter.atTop (nhds 0)
  /-- Divergence of the approximation degrees `deg i → ∞`. -/
  tendsto_deg : Filter.Tendsto deg Filter.atTop Filter.atTop

private lemma card_filter_eq_div_eq_one_sub_normHammingDist {n : ℕ} (hn : 0 < n)
    (σ τ : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun v : Fin n ↦ σ v = τ v).card : ℝ) / (n : ℝ) =
      1 - σ.normHammingDist τ := by
  have hfix : (Finset.univ.filter fun v : Fin n ↦ σ v = τ v) =
      Finset.univ.filter fun v : Fin n ↦ (σ⁻¹ * τ) v = v := by
    refine Finset.filter_congr fun v _ ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  rw [hfix, ← Equiv.Perm.permTrace_fin_eq_card_fixed_div hn,
    ← Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist, sub_sub_cancel]

private lemma one_sub_normHammingDist_le_permTrace_add {n : ℕ} (A B C : Equiv.Perm (Fin n)) :
    1 - A.normHammingDist B ≤ C.permTrace + (A * C).normHammingDist B := by
  have htri := Equiv.Perm.normHammingDist_triangle A B (A * C)
  have hleft : C.normHammingDist 1 = A.normHammingDist (A * C) := by
    rw [Equiv.Perm.normHammingDist_comm, ← Equiv.Perm.normHammingDist_mul_left A 1 C, mul_one]
  rw [Equiv.Perm.normHammingDist_comm B (A * C)] at htri
  rw [Equiv.Perm.permTrace_def, hleft]
  linarith

namespace SoficApproxSeq

section BasicAPI

variable {G : Type*} [Group G]

/-- For any `S : SoficApproxSeq G`, the degree `S.deg i` is eventually strictly positive. -/
theorem eventually_deg_pos (S : SoficApproxSeq G) : ∀ᶠ i in Filter.atTop, 0 < S.deg i :=
  S.tendsto_deg.eventually (Filter.eventually_gt_atTop 0)

/-- The normalized Hamming distance between `S.map i s * S.map i t` and `S.map i (s * t)`
converges to `0` along `Filter.atTop`. -/
theorem tendsto_normHammingDist_mul (S : SoficApproxSeq G) (s t : G) :
    Filter.Tendsto (fun i ↦ (S.map i s * S.map i t).normHammingDist (S.map i (s * t)))
      Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto
      (fun i ↦ 1 - ((Finset.univ.filter fun v : Fin (S.deg i) ↦
        S.map i s (S.map i t v) = S.map i (s * t) v).card : ℝ) / (S.deg i : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (S.tendsto_mul s t)
  refine hsub.congr' ?_
  filter_upwards [S.eventually_deg_pos] with i hi
  have heq : (Finset.univ.filter fun v : Fin (S.deg i) ↦
        (S.map i s * S.map i t) v = S.map i (s * t) v) =
      Finset.univ.filter fun v : Fin (S.deg i) ↦
        S.map i s (S.map i t v) = S.map i (s * t) v := by
    refine Finset.filter_congr fun v _ ↦ ?_
    rw [Equiv.Perm.mul_apply]
  rw [← heq, card_filter_eq_div_eq_one_sub_normHammingDist hi, sub_sub_cancel]

/-- The normalized Hamming distance between `S.map i 1` and the identity permutation `1` converges
to `0` along `Filter.atTop`. -/
theorem tendsto_normHammingDist_one (S : SoficApproxSeq G) :
    Filter.Tendsto (fun i ↦ (S.map i 1).normHammingDist 1) Filter.atTop (nhds 0) := by
  refine (S.tendsto_normHammingDist_mul 1 1).congr fun i ↦ ?_
  rw [mul_one, ← Equiv.Perm.normHammingDist_mul_left (S.map i 1) (S.map i 1) 1, mul_one]

/-- For every non-identity group element `g ≠ 1`, the normalized permutation trace
`(S.map i g).permTrace` converges to `0` along `Filter.atTop`. -/
theorem tendsto_permTrace_ne_one (S : SoficApproxSeq G) {g : G} (hg : g ≠ 1) :
    Filter.Tendsto (fun i ↦ (S.map i g).permTrace) Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto
      (fun i ↦ ((Finset.univ.filter fun v : Fin (S.deg i) ↦
        S.map i g v = S.map i 1 v).card : ℝ) / (S.deg i : ℝ) +
          (S.map i 1).normHammingDist 1)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using (S.tendsto_free hg).add S.tendsto_normHammingDist_one
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ Equiv.Perm.permTrace_nonneg _)
    ?_ hbound
  filter_upwards [S.eventually_deg_pos] with i hi
  rw [card_filter_eq_div_eq_one_sub_normHammingDist hi, Equiv.Perm.permTrace_def]
  have htri := Equiv.Perm.normHammingDist_triangle (S.map i g) 1 (S.map i 1)
  rw [Equiv.Perm.normHammingDist_comm 1 (S.map i 1)] at htri
  linarith

end BasicAPI

section SoficEquivalence

/-- Every group admitting a sofic approximation sequence `S : SoficApproxSeq G` is sofic. -/
theorem isSofic {G : Type*} [Group G] (S : SoficApproxSeq G) : Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  intro F ε hε
  let σ : ∀ i : ℕ, G → Equiv.Perm (Fin (S.deg i)) := fun i g ↦ if g = 1 then 1 else S.map i g
  have hclose : ∀ x : G,
      Filter.Tendsto (fun i ↦ (σ i x).normHammingDist (S.map i x)) Filter.atTop (nhds 0) := by
    intro x
    by_cases hx : x = 1
    · have h1 : (fun i ↦ (σ i x).normHammingDist (S.map i x)) =
          fun i ↦ (S.map i 1).normHammingDist 1 := by
        ext i; simp [σ, hx, Equiv.Perm.normHammingDist_comm]
      rw [h1]
      exact S.tendsto_normHammingDist_one
    · have h0 : (fun i ↦ (σ i x).normHammingDist (S.map i x)) = 0 := by
        ext i; simp [σ, hx]
      rw [h0]
      exact tendsto_const_nhds
  have hmul_ev : ∀ p : F × F, ∀ᶠ i in Filter.atTop,
      (σ i p.1.val * σ i p.2.val).normHammingDist (σ i (p.1.val * p.2.val)) < ε := by
    rintro ⟨⟨g, _⟩, ⟨h, _⟩⟩
    have hsum : Filter.Tendsto (fun i ↦
        (σ i g).normHammingDist (S.map i g) + (σ i h).normHammingDist (S.map i h) +
          (S.map i g * S.map i h).normHammingDist (S.map i (g * h)) +
          (σ i (g * h)).normHammingDist (S.map i (g * h))) Filter.atTop (nhds 0) := by
      simpa only [add_zero] using
        (((hclose g).add (hclose h)).add (S.tendsto_normHammingDist_mul g h)).add
          (hclose (g * h))
    have htend : Filter.Tendsto
        (fun i ↦ (σ i g * σ i h).normHammingDist (σ i (g * h))) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun i ↦ Equiv.Perm.normHammingDist_nonneg _ _) (fun i ↦ ?_) hsum
      have h1 := Equiv.Perm.normHammingDist_triangle (σ i g * σ i h) (S.map i g * S.map i h)
        (σ i (g * h))
      have h2 := Equiv.Perm.normHammingDist_mul_le_add (σ i g) (σ i h) (S.map i g) (S.map i h)
      have h3 := Equiv.Perm.normHammingDist_triangle (S.map i g * S.map i h) (S.map i (g * h))
        (σ i (g * h))
      rw [Equiv.Perm.normHammingDist_comm (S.map i (g * h)) (σ i (g * h))] at h3
      linarith
    exact htend.eventually (gt_mem_nhds hε)
  have hfree_ev : ∀ x : F.erase 1, ∀ᶠ i in Filter.atTop, (σ i x.val).permTrace < ε := by
    rintro ⟨g, hg⟩
    have hne : g ≠ 1 := Finset.ne_of_mem_erase hg
    have hσg : ∀ i, σ i g = S.map i g := fun i ↦ by simp [σ, hne]
    refine ((S.tendsto_permTrace_ne_one hne).eventually (gt_mem_nhds hε)).mono fun i hi ↦ ?_
    dsimp only
    rwa [hσg i]
  obtain ⟨i, hi_pos, hi_mul, hi_free⟩ :=
    (S.eventually_deg_pos.and ((Filter.eventually_all.mpr hmul_ev).and
      (Filter.eventually_all.mpr hfree_ev))).exists
  refine ⟨S.deg i, σ i, (Group.isSoficApprox_iff_normHammingDist F ε (σ i)).mpr
    ⟨hi_pos, by simp [σ], fun g hg h hh ↦ hi_mul (⟨g, hg⟩, ⟨h, hh⟩),
      fun g hg hne ↦ hi_free ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩⟩⟩⟩

end SoficEquivalence

end SoficApproxSeq

section CountableCharacterization

/-- Every countable sofic group admits a sofic approximation sequence `SoficApproxSeq G`. -/
theorem IsSofic.exists_soficApproxSeq {G : Type*} [Group G] [Countable G]
    (hG : Group.IsSofic G) : Nonempty (SoficApproxSeq G) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat G
  let F : ℕ → Finset G := fun k ↦ (Finset.range (k + 1)).image enum
  have hG' := (Group.isSofic_iff G).mp hG
  choose n σ hσ using fun k : ℕ ↦ hG' (F k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  have hn_pos : ∀ k : ℕ, 0 < n k := fun k ↦ ((Group.isSoficApprox_iff _ _ _).mp (hσ k)).1
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨{
    deg := fun k ↦ n k * (k + 1)
    map := fun k g ↦ Equiv.Perm.finAmplify (k + 1) (σ k g)
    tendsto_mul := by
      intro s t
      have hmul_zero : Filter.Tendsto
          (fun k : ℕ ↦ (Equiv.Perm.finAmplify (k + 1) (σ k s) *
            Equiv.Perm.finAmplify (k + 1) (σ k t)).normHammingDist
              (Equiv.Perm.finAmplify (k + 1) (σ k (s * t))))
          Filter.atTop (nhds 0) := by
        obtain ⟨ks, rfl⟩ := henum s
        obtain ⟨kt, rfl⟩ := henum t
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun _ ↦ Equiv.Perm.normHammingDist_nonneg _ _) ?_ htend0
        filter_upwards [Filter.eventually_ge_atTop (max ks kt)] with k hk
        have hks : enum ks ∈ F k := Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
        have hkt : enum kt ∈ F k := Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
        rw [← Equiv.Perm.finAmplify_mul, Equiv.Perm.normHammingDist_finAmplify (Nat.succ_pos k)]
        exact ((hσ k).normHammingDist_lt hks hkt).le
      have hlim1 : Filter.Tendsto
          (fun k : ℕ ↦ 1 - (Equiv.Perm.finAmplify (k + 1) (σ k s) *
            Equiv.Perm.finAmplify (k + 1) (σ k t)).normHammingDist
              (Equiv.Perm.finAmplify (k + 1) (σ k (s * t))))
          Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul_zero
      refine hlim1.congr fun k ↦ ?_
      have hpos : 0 < n k * (k + 1) := Nat.mul_pos (hn_pos k) (Nat.succ_pos k)
      rw [← card_filter_eq_div_eq_one_sub_normHammingDist hpos]
      rfl
    tendsto_free := by
      intro s t hst
      have hne1 : s⁻¹ * t ≠ 1 := fun h ↦ hst (inv_mul_eq_one.mp h)
      have hbound : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa only [add_zero] using htend0.add htend0
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hbound
      obtain ⟨ks, hks_eq⟩ := henum s
      obtain ⟨kst, hkst_eq⟩ := henum (s⁻¹ * t)
      filter_upwards [Filter.eventually_ge_atTop (max ks kst)] with k hk
      have hpos : 0 < n k * (k + 1) := Nat.mul_pos (hn_pos k) (Nat.succ_pos k)
      rw [card_filter_eq_div_eq_one_sub_normHammingDist hpos]
      have htri := one_sub_normHammingDist_le_permTrace_add
        (Equiv.Perm.finAmplify (k + 1) (σ k s))
        (Equiv.Perm.finAmplify (k + 1) (σ k t))
        (Equiv.Perm.finAmplify (k + 1) (σ k (s⁻¹ * t)))
      have hC_lt : (Equiv.Perm.finAmplify (k + 1) (σ k (s⁻¹ * t))).permTrace <
          1 / ((k : ℝ) + 1) := by
        rw [Equiv.Perm.permTrace_finAmplify (Nat.succ_pos k)]
        have hk_mem : s⁻¹ * t ∈ F k := hkst_eq ▸
          Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
        exact ((Group.isSoficApprox_iff _ _ _).mp (hσ k)).2.2.2 (s⁻¹ * t) hk_mem hne1
      have hAC_lt : (Equiv.Perm.finAmplify (k + 1) (σ k s) *
          Equiv.Perm.finAmplify (k + 1) (σ k (s⁻¹ * t))).normHammingDist
            (Equiv.Perm.finAmplify (k + 1) (σ k t)) < 1 / ((k : ℝ) + 1) := by
        have hks_mem : s ∈ F k := hks_eq ▸
          Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
        have hkst_mem : s⁻¹ * t ∈ F k := hkst_eq ▸
          Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
        have hlt := (hσ k).normHammingDist_lt hks_mem hkst_mem
        rw [mul_inv_cancel_left] at hlt
        rw [← Equiv.Perm.finAmplify_mul, Equiv.Perm.normHammingDist_finAmplify (Nat.succ_pos k)]
        exact hlt
      exact htri.trans (add_lt_add hC_lt hAC_lt).le
    tendsto_deg := by
      refine Filter.tendsto_atTop_mono (fun k ↦ ?_) Filter.tendsto_id
      exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_left (k + 1) (hn_pos k)) }⟩

/-- A countable group `G` is sofic if and only if it admits a sofic approximation sequence
`SoficApproxSeq G`. -/
theorem isSofic_iff_nonempty_soficApproxSeq {G : Type*} [Group G] [Countable G] :
    Group.IsSofic G ↔ Nonempty (SoficApproxSeq G) :=
  ⟨fun hG ↦ hG.exists_soficApproxSeq, fun ⟨S⟩ ↦ S.isSofic⟩

end CountableCharacterization

section Witnesses

/-- Concrete sofic approximation sequence for `Multiplicative ℤ` via left translation on
`ZMod (i + 1) = Fin (i + 1)`. -/
@[expose]
def intSoficApproxSeq : SoficApproxSeq (Multiplicative ℤ) where
  deg i := i + 1
  map i k := (ZMod.finEquiv (i + 1)).symm.toEquiv.permCongr
    (Equiv.addLeft ((Multiplicative.toAdd k : ℤ) : ZMod (i + 1)))
  tendsto_mul s t := by
    refine Filter.Tendsto.congr (fun i ↦ ?_) tendsto_const_nhds
    let e : ZMod (i + 1) ≃ Fin (i + 1) := (ZMod.finEquiv (i + 1)).symm.toEquiv
    have hagree : ∀ v : Fin (i + 1),
        (e.permCongr (Equiv.addLeft ((Multiplicative.toAdd s : ℤ) : ZMod (i + 1))))
          ((e.permCongr (Equiv.addLeft ((Multiplicative.toAdd t : ℤ) : ZMod (i + 1)))) v) =
          (e.permCongr (Equiv.addLeft ((Multiplicative.toAdd (s * t) : ℤ) : ZMod (i + 1)))) v := by
      intro v
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
      change e (((Multiplicative.toAdd s : ℤ) : ZMod (i + 1)) +
          (((Multiplicative.toAdd t : ℤ) : ZMod (i + 1)) + e.symm v)) =
        e (((Multiplicative.toAdd (s * t) : ℤ) : ZMod (i + 1)) + e.symm v)
      rw [toAdd_mul, Int.cast_add, add_assoc]
    have hpos : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [Finset.filter_eq_self.mpr (fun v _ ↦ hagree v), Finset.card_univ, Fintype.card_fin,
      div_self hpos]
  tendsto_free s t hst := by
    let a : ℤ := Multiplicative.toAdd s
    let b : ℤ := Multiplicative.toAdd t
    have hab : a ≠ b := fun h ↦ hst (Multiplicative.toAdd.injective h)
    have hpos_ba : 0 < (b - a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hab.symm)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (b - a).natAbs] with i hi
    let e : ZMod (i + 1) ≃ Fin (i + 1) := (ZMod.finEquiv (i + 1)).symm.toEquiv
    have hne_mod : (a : ZMod (i + 1)) ≠ (b : ZMod (i + 1)) := by
      intro hmod
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
      have hdvd : i + 1 ∣ (b - a).natAbs := Int.natCast_dvd.mp hmod
      have hle := Nat.le_of_dvd hpos_ba hdvd
      omega
    have hempty : ∀ v : Fin (i + 1),
        (e.permCongr (Equiv.addLeft (a : ZMod (i + 1)))) v ≠
          (e.permCongr (Equiv.addLeft (b : ZMod (i + 1)))) v := by
      intro v h
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply] at h
      change e ((a : ZMod (i + 1)) + e.symm v) = e ((b : ZMod (i + 1)) + e.symm v) at h
      exact hne_mod (add_right_cancel (e.injective h))
    rw [Finset.filter_eq_empty_iff.mpr (fun v _ ↦ hempty v), Finset.card_empty, Nat.cast_zero,
      zero_div]
  tendsto_deg := Filter.tendsto_atTop_mono Nat.le_succ Filter.tendsto_id

/-- Degree at stage `i` of `Group.intSoficApproxSeq` equals `i + 1`. -/
@[simp, grind =]
theorem intSoficApproxSeq_deg (i : ℕ) : intSoficApproxSeq.deg i = i + 1 := rfl

/-- Approximating permutation at stage `i` of `Group.intSoficApproxSeq` equals left addition by
`(Multiplicative.toAdd k : ZMod (i + 1))` transported along `(ZMod.finEquiv (i + 1)).symm`. -/
@[simp, grind =]
theorem intSoficApproxSeq_map (i : ℕ) (k : Multiplicative ℤ) :
    intSoficApproxSeq.map i k =
      (ZMod.finEquiv (i + 1)).symm.toEquiv.permCongr
        (Equiv.addLeft ((Multiplicative.toAdd k : ℤ) : ZMod (i + 1))) := rfl

/-- Negative witness: the constant identity permutation sequence `fun _ _ ↦ 1` on `Fin (i + 1)`
fails asymptotic freeness (`tendsto_free`) on `Multiplicative ℤ`. -/
theorem not_isFree_const_int_soficApprox :
    ¬ ∀ ⦃s t : Multiplicative ℤ⦄, s ≠ t →
      Filter.Tendsto
        (fun i : ℕ ↦
          ((Finset.univ.filter fun v : Fin (i + 1) ↦
            (fun (_ : ℕ) (_ : Multiplicative ℤ) ↦
              (1 : Equiv.Perm (Fin (i + 1)))) i s v =
            (fun (_ : ℕ) (_ : Multiplicative ℤ) ↦
              (1 : Equiv.Perm (Fin (i + 1)))) i t v).card : ℝ) / ((i + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
  intro h
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by simp
  have htend := h hne
  have hconst : (fun i : ℕ ↦
      ((Finset.univ.filter fun v : Fin (i + 1) ↦
        (1 : Equiv.Perm (Fin (i + 1))) v =
          (1 : Equiv.Perm (Fin (i + 1))) v).card : ℝ) / ((i + 1 : ℕ) : ℝ)) =
      fun _ ↦ (1 : ℝ) := by
    ext i
    rw [Finset.filter_eq_self.mpr (fun _ _ ↦ rfl), Finset.card_univ, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, div_self (by positivity)]
  dsimp only at htend
  rw [hconst] at htend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h10

end Witnesses

end Group

end
