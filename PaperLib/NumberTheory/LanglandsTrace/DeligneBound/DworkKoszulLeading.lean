module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkSpace

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# General Dwork Koszul Complex and Leading Regular-Sequence Homotopy

Parts 1 and 2 of the Dwork Koszul construction in dimension `n = m + 1`:

- Koszul Banach spaces `KoszulSpace p m ρ r`, isometric equivalence `koszulToWeighted` to
  `WeightedC0`, top-degree equivalence `koszulTopEquiv`, restriction `koszulRestrict`, and
  general Koszul differential `koszulDiff` with `d_{r+1} ∘ d_r = 0`.
- Leading regular sequence `leadingOp i` (multiplication by `x_i - x_m`), prefix substitution
  `substPrefix k`, division `divLeading i`, monomial projection `leadingProj` (`π₀`) onto
  `⊕_{j=0}^m (TateDisk · x_m^j)` with coordinates `projCoord j`, and explicit contracting
  homotopy `leadingHomotopy` (`s̃₀`) of norm `≤ p^{-ρ}` satisfying `d₀ s̃₀ = id - π₀` in top degree.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators NNReal

/-! ### Part 1: Koszul Indexing, Banach Spaces, and General Koszul Differential -/

/-- Index set of `r`-element subsets of `Fin m` for degree-`r` Koszul forms. -/
abbrev KoszulIdx (m r : ℕ) := { S : Finset (Fin m) // S.card = r }

/-- Degree-`r` Koszul Banach space of `r`-forms with coefficients in `DworkSpace p (m + 1) ρ`. -/
abbrev KoszulSpace (p : ℕ) [Fact p.Prime] (m : ℕ) (ρ : ℝ) (r : ℕ) :=
  KoszulIdx m r → DworkSpace p (m + 1) ρ

/-- Unique index in top degree `r = m`. -/
def topKoszulIdx (m : ℕ) : KoszulIdx m m := ⟨Finset.univ, Finset.card_fin m⟩

lemma koszulIdx_top_eq {m : ℕ} (S : KoszulIdx m m) : S = topKoszulIdx m :=
  Subtype.ext (Finset.eq_univ_of_card S.val (by simp [S.property]))

/-- Koszul sign exponent `|{j ∈ S : j < i}|`. -/
def koszulSign {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℕ :=
  (S.filter (· < i)).card

section KoszulGeneral

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}

instance (r : ℕ) : IsUltrametricDist (KoszulSpace p m ρ r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun ω₁ ω₂ =>
    (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun S =>
      (DworkSpace.norm_add_le_max (ω₁ S) (ω₂ S)).trans
        (max_le_max (norm_le_pi_norm ω₁ S) (norm_le_pi_norm ω₂ S))

/-- Underlying `WeightedC0` map of `koszulToWeighted`. -/
def koszulToWeightedFun {r : ℕ} (ω : KoszulSpace p m ρ r) :
    WeightedC0 p (KoszulIdx m r × (Fin (m + 1) → ℕ)) (fun sv => dworkWeight p (m + 1) ρ sv.2) :=
  ⟨fun sv => (ω sv.1).coeff sv.2, by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hfin : ∀ S : KoszulIdx m r,
        { v : Fin (m + 1) → ℕ | ε ≤ ‖(ω S).coeff v‖ * (dworkWeight p (m + 1) ρ v).val }.Finite :=
      fun S => WeightedC0.finite_ge_of_tendsto_zero (ω S).toWeighted hε
    have hunion : (⋃ S : KoszulIdx m r,
        { sv : KoszulIdx m r × (Fin (m + 1) → ℕ) |
          sv.1 = S ∧ ε ≤ ‖(ω S).coeff sv.2‖ * (dworkWeight p (m + 1) ρ sv.2).val }).Finite :=
      Set.finite_iUnion fun S =>
        ((hfin S).image (fun v => (S, v))).subset fun sv hsv =>
          ⟨sv.2, hsv.2, Prod.ext hsv.1.symm rfl⟩
    filter_upwards [hunion.compl_mem_cofinite] with sv hsv
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p (m + 1) ρ sv.2).property.le)]
    exact lt_of_not_ge fun hge => hsv (Set.mem_iUnion.mpr ⟨sv.1, rfl, hge⟩)⟩

@[simp] lemma koszulToWeightedFun_apply {r : ℕ} (ω : KoszulSpace p m ρ r)
    (sv : KoszulIdx m r × (Fin (m + 1) → ℕ)) :
    koszulToWeightedFun ω sv = (ω sv.1).coeff sv.2 := rfl

/-- Isometric equivalence identifying `KoszulSpace p m ρ r` with a `WeightedC0` Banach space. -/
def koszulToWeighted (r : ℕ) :
    KoszulSpace p m ρ r ≃ᵢ
      WeightedC0 p (KoszulIdx m r × (Fin (m + 1) → ℕ))
        (fun sv => dworkWeight p (m + 1) ρ sv.2) where
  toFun := koszulToWeightedFun
  invFun w S := DworkSpace.ofFun (fun v => w (S, v)) <|
    (w.tendsto_zero).comp (Function.Injective.tendsto_cofinite (fun _ _ h => (Prod.mk.inj h).2))
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun ω₁ ω₂ => by
    rw [dist_eq_norm, dist_eq_norm]
    refine le_antisymm ?_ ?_
    · refine (WeightedC0.norm_le_iff (norm_nonneg _)).mpr fun sv => ?_
      change ‖(ω₁ sv.1 - ω₂ sv.1).coeff sv.2‖ * (dworkWeight p (m + 1) ρ sv.2).val ≤ ‖ω₁ - ω₂‖
      exact (DworkSpace.term_le_norm (ω₁ sv.1 - ω₂ sv.1) sv.2).trans
        (norm_le_pi_norm (ω₁ - ω₂) sv.1)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S =>
        (DworkSpace.norm_le_iff (norm_nonneg _)).mpr fun v => ?_
      exact WeightedC0.term_le_norm (koszulToWeightedFun ω₁ - koszulToWeightedFun ω₂) (S, v)

/-- Isometric linear equivalence `KoszulSpace p m ρ m ≃L[ℂ_[p]] DworkSpace p (m + 1) ρ`. -/
def koszulTopEquiv : KoszulSpace p m ρ m ≃L[ℂ_[p]] DworkSpace p (m + 1) ρ where
  toFun ω := ω (topKoszulIdx m)
  invFun f _ := f
  left_inv ω := funext fun S => by rw [koszulIdx_top_eq S]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_apply (topKoszulIdx m)
  continuous_invFun := continuous_pi fun _ => continuous_id

@[simp] lemma koszulTopEquiv_apply (ω : KoszulSpace p m ρ m) :
    koszulTopEquiv ω = ω (topKoszulIdx m) := rfl

@[simp] lemma koszulTopEquiv_symm_apply (f : DworkSpace p (m + 1) ρ) (S : KoszulIdx m m) :
    koszulTopEquiv.symm f S = f := rfl

lemma norm_koszulTopEquiv (ω : KoszulSpace p m ρ m) : ‖koszulTopEquiv ω‖ = ‖ω‖ :=
  le_antisymm (norm_le_pi_norm ω (topKoszulIdx m))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S => by
      rw [koszulIdx_top_eq S, koszulTopEquiv_apply])

lemma norm_koszulTopEquiv_symm (f : DworkSpace p (m + 1) ρ) :
    ‖(koszulTopEquiv.symm f : KoszulSpace p m ρ m)‖ = ‖f‖ := by
  simpa using (norm_koszulTopEquiv (koszulTopEquiv.symm f)).symm

private lemma koszulSign_erase_of_lt {S : Finset (Fin m)} {i j : Fin m} (hij : i < j) :
    koszulSign (S.erase j) i = koszulSign S i := by
  unfold koszulSign; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(h.2.trans hij).ne, h.1⟩, h.2⟩⟩

private lemma koszulSign_erase_of_gt {S : Finset (Fin m)} {i j : Fin m} (hi : i ∈ S)
    (hij : i < j) : koszulSign (S.erase i) j + 1 = koszulSign S j := by
  unfold koszulSign
  have heq : (S.erase i).filter (· < j) = (S.filter (· < j)).erase i := by
    ext k; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hij⟩)]

private lemma koszulSign_insert_of_gt {S : Finset (Fin m)} {i j : Fin m} (hi : i ∉ S)
    (hij : i < j) : koszulSign (insert i S) j = koszulSign S j + 1 := by
  have heq := koszulSign_erase_of_gt (S := insert i S) (Finset.mem_insert_self i S) hij
  rw [Finset.erase_insert hi] at heq; exact heq.symm

/-- General Koszul differential `d_r : KoszulSpace p m ρ r →L[ℂ_[p]] KoszulSpace p m ρ (r + 1)`
associated to a tuple of operators `ops : Fin m → End(DworkSpace p (m + 1) ρ)`. -/
def koszulDiff (ops : Fin m → DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ) (r : ℕ) :
    KoszulSpace p m ρ r →L[ℂ_[p]] KoszulSpace p m ρ (r + 1) :=
  LinearMap.mkContinuous
    { toFun := fun ω T =>
        ∑ i ∈ T.val.attach,
          (-1 : ℂ_[p]) ^ koszulSign T.val i.val •
            ops i.val (ω ⟨T.val.erase i.val, by
              rw [Finset.card_erase_of_mem i.property, T.property]; rfl⟩)
      map_add' := fun ω₁ ω₂ => funext fun T => by
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c ω => funext fun T => by
        simp only [Pi.smul_apply, map_smul, smul_comm c, Finset.smul_sum, RingHom.id_apply] }
    (∑ i : Fin m, ‖ops i‖) fun ω => by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun i _ => norm_nonneg (ops i)) (norm_nonneg ω))).mpr fun T => ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact ((ops i.val).le_opNorm _).trans (mul_le_mul
        (Finset.single_le_sum (fun k _ => norm_nonneg (ops k)) (Finset.mem_univ i.val))
        (norm_le_pi_norm ω _) (norm_nonneg _)
        (Finset.sum_nonneg fun k _ => norm_nonneg (ops k)))

lemma koszulDiff_apply (ops : Fin m → DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ)
    (r : ℕ) (ω : KoszulSpace p m ρ r) (T : KoszulIdx m (r + 1)) :
    koszulDiff ops r ω T =
      ∑ i ∈ T.val.attach,
        (-1 : ℂ_[p]) ^ koszulSign T.val i.val •
          ops i.val (ω ⟨T.val.erase i.val, by
            rw [Finset.card_erase_of_mem i.property, T.property]; rfl⟩) := rfl

lemma norm_koszulDiff_le (ops : Fin m → DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ)
    (r : ℕ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖ops i‖ ≤ C) : ‖koszulDiff ops r‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun ω =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg ω))).mpr fun T =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC (norm_nonneg ω))
        fun i _ => by
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact ((ops i.val).le_opNorm _).trans
          (mul_le_mul (h i.val) (norm_le_pi_norm ω _) (norm_nonneg _) hC)

lemma koszulDiff_add
    (ops₁ ops₂ : Fin m → DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ) (r : ℕ) :
    koszulDiff (fun i => ops₁ i + ops₂ i) r = koszulDiff ops₁ r + koszulDiff ops₂ r := by
  ext ω T
  simp only [FunLike.coe_add, Pi.add_apply, koszulDiff_apply, smul_add,
    Finset.sum_add_distrib]

lemma koszulDiff_smul (c : ℂ_[p])
    (ops : Fin m → DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ) (r : ℕ) :
    koszulDiff (fun i => c • ops i) r = c • koszulDiff ops r := by
  ext ω T
  simp only [FunLike.coe_smul, Pi.smul_apply, koszulDiff_apply, Finset.smul_sum,
    smul_comm c]

/-- Complex identity `d_{r+1} ∘ d_r = 0` for pairwise commuting operators `ops`. -/
theorem koszulDiff_comp_koszulDiff
    (ops : Fin m → DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ)
    (hcomm : ∀ i j, (ops i).comp (ops j) = (ops j).comp (ops i)) (r : ℕ) :
    (koszulDiff ops (r + 1)).comp (koszulDiff ops r) = 0 := by
  refine ContinuousLinearMap.ext fun ω => funext fun T => ?_
  change koszulDiff ops (r + 1) (koszulDiff ops r ω) T = 0
  simp only [koszulDiff_apply, map_sum, map_smul, Finset.smul_sum]
  let F : (i : Fin m) → (j : Fin m) → DworkSpace p (m + 1) ρ := fun i j =>
    if h : i ∈ T.val ∧ j ∈ T.val.erase i then
      ((-1 : ℂ_[p]) ^ (koszulSign T.val i + koszulSign (T.val.erase i) j)) •
        ops i (ops j (ω ⟨(T.val.erase i).erase j, by
          rw [Finset.card_erase_of_mem h.2, Finset.card_erase_of_mem h.1, T.property]; rfl⟩))
    else 0
  have hsum_eq :
      (∑ i ∈ T.val.attach, ∑ j ∈ (T.val.erase i.val).attach,
        (-1 : ℂ_[p]) ^ koszulSign T.val i.val • (-1 : ℂ_[p]) ^ koszulSign
            (T.val.erase i.val) j.val •
          ops i.val (ops j.val (ω ⟨(T.val.erase i.val).erase j.val, by
            rw [Finset.card_erase_of_mem j.property, Finset.card_erase_of_mem i.property,
                T.property]; rfl⟩))) =
      ∑ q ∈ T.val.sigma (fun i => T.val.erase i), F q.1 q.2 := by
    rw [Finset.sum_sigma, ← Finset.sum_attach T.val]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach (T.val.erase i.val)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [F]; rw [dite_eq_left ⟨i.property, j.property⟩, smul_smul, pow_add]
  rw [hsum_eq]
  let S_pair := T.val.sigma (fun i => T.val.erase i)
  rw [← Finset.sum_filter_add_sum_filter_not S_pair (fun q => q.1 < q.2)]
  have hswap :
      (∑ q ∈ S_pair.filter (fun q => ¬ q.1 < q.2), F q.1 q.2) =
      ∑ q ∈ S_pair.filter (fun q => q.1 < q.2), -F q.1 q.2 := by
    refine Finset.sum_nbij' (fun q => ⟨q.2, q.1⟩) (fun q => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [S_pair, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase] at hq ⊢
      exact ⟨⟨hq.1.2.2, hq.1.2.1.symm, hq.1.1⟩, lt_of_le_of_ne (not_lt.mp hq.2) hq.1.2.1⟩
    · intro q hq
      simp only [S_pair, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase] at hq ⊢
      exact ⟨⟨hq.1.2.2, hq.1.2.1.symm, hq.1.1⟩, not_lt.mpr hq.2.le⟩
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
    · intro q hq
      simp only [S_pair, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase] at hq
      have hlt : q.2 < q.1 := lt_of_le_of_ne (not_lt.mp hq.2) hq.1.2.1
      have h1 : q.1 ∈ T.val ∧ q.2 ∈ T.val.erase q.1 := ⟨hq.1.1, Finset.mem_erase.mpr hq.1.2⟩
      have h2 : q.2 ∈ T.val ∧ q.1 ∈ T.val.erase q.2 :=
        ⟨hq.1.2.2, Finset.mem_erase.mpr ⟨hq.1.2.1.symm, hq.1.1⟩⟩
      dsimp only [F]; rw [dite_eq_left h1, dite_eq_left h2]
      have hsub : (⟨(T.val.erase q.1).erase q.2, by
            rw [Finset.card_erase_of_mem h1.2, Finset.card_erase_of_mem h1.1, T.property]; rfl⟩ :
            KoszulIdx m r) =
          ⟨(T.val.erase q.2).erase q.1, by
            rw [Finset.card_erase_of_mem h2.2, Finset.card_erase_of_mem h2.1, T.property]; rfl⟩ :=
        Subtype.ext Finset.erase_right_comm
      have hsign : koszulSign T.val q.1 + koszulSign (T.val.erase q.1) q.2 =
          koszulSign T.val q.2 + koszulSign (T.val.erase q.2) q.1 + 1 := by
        rw [koszulSign_erase_of_lt hlt, ← koszulSign_erase_of_gt hq.1.2.2 hlt]; omega
      rw [hsub, hsign, pow_succ, mul_neg_one, neg_smul]
      congr 1; congr 1
      exact congr_arg (fun L => L (ω ⟨(T.val.erase q.2).erase q.1, by
        rw [Finset.card_erase_of_mem h2.2, Finset.card_erase_of_mem h2.1, T.property]; rfl⟩))
        (hcomm q.1 q.2)
  rw [hswap, Finset.sum_neg_distrib, add_neg_cancel]

/-- Componentwise restriction on Koszul spaces `KoszulSpace p m ρ₂ r →L KoszulSpace p m ρ₁ r`. -/
def koszulRestrict {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (r : ℕ) :
    KoszulSpace p m ρ₂ r →L[ℂ_[p]] KoszulSpace p m ρ₁ r :=
  ContinuousLinearMap.pi fun S =>
    (DworkSpace.restrictCLM h).comp (ContinuousLinearMap.proj (R := ℂ_[p]) S)

lemma koszulRestrict_comp_diff {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂)
    (ops₁ : Fin m → DworkSpace p (m + 1) ρ₁ →L[ℂ_[p]] DworkSpace p (m + 1) ρ₁)
    (ops₂ : Fin m → DworkSpace p (m + 1) ρ₂ →L[ℂ_[p]] DworkSpace p (m + 1) ρ₂)
    (hcompat : ∀ i f, DworkSpace.restrict h (ops₂ i f) = ops₁ i (DworkSpace.restrict h f)) (r : ℕ) :
    (koszulRestrict h (r + 1)).comp (koszulDiff ops₂ r) =
      (koszulDiff ops₁ r).comp (koszulRestrict h r) := by
  refine ContinuousLinearMap.ext fun ω => funext fun T => ?_
  simp only [ContinuousLinearMap.comp_apply, koszulRestrict, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, DworkSpace.restrictCLM_apply, koszulDiff_apply, map_sum,
    map_smul, hcompat]

end KoszulGeneral

/-! ### Part 2: Leading Koszul Complex (`x_i - x_m`), Homotopy, and Monomial Projection `π₀` -/

section LeadingKoszul

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}

private lemma var_eq_monomial (j : Fin (m + 1)) :
    (DworkSpace.var j : DworkSpace p (m + 1) ρ) = DworkSpace.monomial (Pi.single j 1) 1 := rfl

omit [Fact p.Prime] in
private lemma sum_pi_single_nat (j : Fin (m + 1)) (k : ℕ) :
    ∑ l : Fin (m + 1), Pi.single j k l = k := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Leading regular-sequence element `x_i - x_m` in `DworkSpace p (m + 1) ρ`. -/
def leadingElem (i : Fin m) : DworkSpace p (m + 1) ρ :=
  DworkSpace.var i.castSucc - DworkSpace.var (Fin.last m)

/-- Multiplication by `x_i - x_m` on `DworkSpace p (m + 1) ρ`. -/
def leadingOp (i : Fin m) : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  DworkSpace.mulLeftCLM (leadingElem i)

lemma leadingOp_apply (i : Fin m) (f : DworkSpace p (m + 1) ρ) :
    leadingOp i f = (DworkSpace.var i.castSucc - DworkSpace.var (Fin.last m)) * f := rfl

lemma leadingOp_comm (i j : Fin m) :
    (leadingOp i : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp (leadingOp j) =
      (leadingOp j).comp (leadingOp i) := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [ContinuousLinearMap.comp_apply, leadingOp_apply]; ring

lemma leadingOp_monomial (i : Fin m) (v : Fin (m + 1) → ℕ) :
    leadingOp i (DworkSpace.monomial v 1 : DworkSpace p (m + 1) ρ) =
      DworkSpace.monomial (v + Pi.single i.castSucc 1) 1 -
        DworkSpace.monomial (v + Pi.single (Fin.last m) 1) 1 := by
  rw [leadingOp_apply, sub_mul, var_eq_monomial, var_eq_monomial,
    DworkSpace.monomial_mul_monomial, DworkSpace.monomial_mul_monomial, one_mul,
    add_comm (Pi.single i.castSucc 1), add_comm (Pi.single (Fin.last m) 1)]

/-- Total degree `∑ j, v j` of a multi-index `v : Fin (m + 1) → ℕ`. -/
def totalDeg (v : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), v j

private lemma dworkWeight_eq_of_totalDeg_eq {u v : Fin (m + 1) → ℕ}
    (h : totalDeg u = totalDeg v) :
    (dworkWeight p (m + 1) ρ u).val = (dworkWeight p (m + 1) ρ v).val := by
  simp only [dworkWeight_val]
  congr 2; exact_mod_cast h

/-- Multi-index map substituting `x_j ↦ x_m` for all `j < k`. -/
def substPrefixIdx (k : ℕ) (v : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  fun j =>
    if j = Fin.last m then v (Fin.last m) + ∑ i : Fin m with i.val < k, v i.castSucc
    else if j.val < k then 0
    else v j

private lemma totalDeg_substPrefixIdx (k : ℕ) (v : Fin (m + 1) → ℕ) :
    totalDeg (substPrefixIdx k v) = totalDeg v := by
  unfold totalDeg
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [substPrefixIdx, ↓reduceIte, Fin.castSucc_ne_last, Fin.val_castSucc]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < k)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
      if i.val < k then 0 else v i.castSucc) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < k),
      if i.val < k then 0 else v i.castSucc) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < k), v i.castSucc :=
    Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < k)
    (f := fun i : Fin m => v i.castSucc)
  rw [h1, zero_add, h2]; omega

/-- Prefix substitution operator `P_k` mapping `x_0, ..., x_{k-1} ↦ x_m`. -/
def substPrefix (k : ℕ) : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  DworkSpace.mkCLM (fun v => DworkSpace.monomial (substPrefixIdx k v) 1) 1 zero_le_one fun v => by
    rw [one_mul, DworkSpace.norm_monomial, norm_one, one_mul,
      dworkWeight_eq_of_totalDeg_eq (totalDeg_substPrefixIdx k v)]

lemma substPrefix_monomial (k : ℕ) (v : Fin (m + 1) → ℕ) :
    substPrefix k (DworkSpace.monomial v 1 : DworkSpace p (m + 1) ρ) =
      DworkSpace.monomial (substPrefixIdx k v) 1 := by
  simp [substPrefix]

lemma norm_substPrefix_le (k : ℕ) :
    ‖(substPrefix k : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _)‖ ≤ 1 :=
  DworkSpace.norm_mkCLM_le _ _ _ _

lemma substPrefix_zero :
    (substPrefix 0 : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _) = ContinuousLinearMap.id ℂ_[p] _ := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  rw [substPrefix_monomial, ContinuousLinearMap.id_apply]
  congr 1; ext j; simp only [substPrefixIdx, Nat.not_lt_zero, Finset.filter_false,
    Finset.sum_empty, add_zero, ↓reduceIte]
  split_ifs with h
  · rw [h]
  · rfl

lemma substPrefix_comp_leadingOp_of_lt {k : ℕ} {i : Fin m} (hik : i.val < k) :
    (substPrefix k : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp (leadingOp i) = 0 := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  change substPrefix k (leadingOp i (DworkSpace.monomial v 1)) = 0
  rw [leadingOp_monomial, map_sub, substPrefix_monomial, substPrefix_monomial]
  suffices h : substPrefixIdx k (v + Pi.single i.castSucc 1) =
      substPrefixIdx k (v + Pi.single (Fin.last m) 1) by rw [h, sub_self]
  ext j; simp only [substPrefixIdx]
  split_ifs with hlast hj
  · simp only [Pi.add_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm,
      Pi.single_eq_same, add_zero]
    have hsum1 : (∑ l : Fin m with l.val < k,
        (v l.castSucc + Pi.single (M := fun _ => ℕ) i.castSucc 1 l.castSucc)) =
        (∑ l : Fin m with l.val < k, v l.castSucc) + 1 := by
      rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Fin.castSucc_injective m |>.ne hli]
      · exact fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩) hnot
    have hsum2 : (∑ l : Fin m with l.val < k,
        (v l.castSucc + Pi.single (M := fun _ => ℕ) (Fin.last m) 1 l.castSucc)) =
        ∑ l : Fin m with l.val < k, v l.castSucc :=
      Finset.sum_congr rfl fun l _ => by simp [Fin.castSucc_ne_last l]
    rw [hsum1, hsum2]; omega
  · rfl
  · have hji : j ≠ i.castSucc := fun heq => hj (by rw [heq]; exact hik)
    simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hlast]

lemma substPrefix_comp_leadingOp_of_ge {k : ℕ} {i : Fin m} (hki : k ≤ i.val) :
    (substPrefix k : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp (leadingOp i) =
      (leadingOp i).comp (substPrefix k) := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, leadingOp_monomial, map_sub, substPrefix_monomial]
  have h1 : substPrefixIdx k (v + Pi.single i.castSucc 1) =
      substPrefixIdx k v + Pi.single i.castSucc 1 := by
    ext j; simp only [substPrefixIdx, Pi.add_apply]
    have hsum : (∑ l : Fin m with l.val < k,
        (v l.castSucc + Pi.single (M := fun _ => ℕ) i.castSucc 1 l.castSucc)) =
        ∑ l : Fin m with l.val < k, v l.castSucc :=
      Finset.sum_congr rfl fun l hl => by
        have hli : l ≠ i := fun h => by
          have := (Finset.mem_filter.mp hl).2; subst h; omega
        simp [Fin.castSucc_injective m |>.ne hli]
    split_ifs with hlast hj
    · subst hlast; simp [hsum]
    · have hji : j ≠ i.castSucc := fun h => by rw [h] at hj; exact (not_lt.mpr hki) hj
      simp [Pi.single_eq_of_ne hji]
    · rfl
  have h2 : substPrefixIdx k (v + Pi.single (Fin.last m) 1) =
      substPrefixIdx k v + Pi.single (Fin.last m) 1 := by
    ext j; simp only [substPrefixIdx, Pi.add_apply]
    have hsum : (∑ l : Fin m with l.val < k,
        (v l.castSucc + Pi.single (M := fun _ => ℕ) (Fin.last m) 1 l.castSucc)) =
        ∑ l : Fin m with l.val < k, v l.castSucc :=
      Finset.sum_congr rfl fun l _ => by simp [Fin.castSucc_ne_last l]
    split_ifs with hlast hj
    · subst hlast; simp only [Pi.single_eq_same, hsum]; omega
    · simp [Pi.single_eq_of_ne hlast]
    · simp [Pi.single_eq_of_ne hlast]
  rw [h1, h2]

/-- Multi-index appearing at step `b < v i.castSucc` in `(x_i^{v_i} - x_m^{v_i}) / (x_i - x_m)`. -/
def stepIdx (i : Fin m) (v : Fin (m + 1) → ℕ) (b : ℕ) : Fin (m + 1) → ℕ :=
  fun j =>
    if j = i.castSucc then b
    else if j = Fin.last m then v (Fin.last m) + (v i.castSucc - 1 - b)
    else v j

private lemma totalDeg_stepIdx (i : Fin m) (v : Fin (m + 1) → ℕ) {b : ℕ} (hb : b < v i.castSucc) :
    totalDeg (stepIdx i v b) + 1 = totalDeg v := by
  unfold totalDeg
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [stepIdx, (Fin.castSucc_ne_last i).symm, ↓reduceIte, Fin.castSucc_ne_last]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun l : Fin m => v l.castSucc) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : (∑ l ∈ Finset.univ.erase i, if l.castSucc = i.castSucc then b else v l.castSucc) =
      ∑ l ∈ Finset.univ.erase i, v l.castSucc :=
    Finset.sum_congr rfl fun l hl => by
      simp [Fin.castSucc_injective m |>.ne (Finset.ne_of_mem_erase hl)]
  rw [hrest]; omega

/-- Single-variable division operator `h_i` satisfying `h_i ∘ (x_i - x_m) = id` and
`‖h_i‖ ≤ p^{-ρ}`. -/
def divLeading (i : Fin m) : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  DworkSpace.mkCLM
    (fun v => ∑ b ∈ Finset.range (v i.castSucc), DworkSpace.monomial (stepIdx i v b) 1)
    ((p : ℝ) ^ (-ρ)) (Real.rpow_nonneg (Nat.cast_nonneg p) _) fun v => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) (dworkWeight p (m +
            1) ρ v).property.le)
        fun b hb => ?_
      have hblt : b < v i.castSucc := Finset.mem_range.mp hb
      rw [DworkSpace.norm_monomial, norm_one, one_mul, dworkWeight_val, dworkWeight_val,
        ← Real.rpow_add hp_pos]
      refine le_of_eq (congr_arg ((p : ℝ) ^ ·) ?_)
      have hdeg : ((totalDeg (stepIdx i v b) : ℕ) : ℝ) + 1 = ((totalDeg v : ℕ) : ℝ) := by
        exact_mod_cast totalDeg_stepIdx i v hblt
      unfold totalDeg at hdeg; push_cast at hdeg; rw [← hdeg]; ring

lemma divLeading_monomial (i : Fin m) (v : Fin (m + 1) → ℕ) :
    divLeading i (DworkSpace.monomial v 1 : DworkSpace p (m + 1) ρ) =
      ∑ b ∈ Finset.range (v i.castSucc), DworkSpace.monomial (stepIdx i v b) 1 := by
  simp [divLeading]

lemma norm_divLeading_le (i : Fin m) :
    ‖(divLeading i : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _)‖ ≤ (p : ℝ) ^ (-ρ) :=
  DworkSpace.norm_mkCLM_le _ _ _ _

lemma divLeading_comp_leadingOp_self (i : Fin m) :
    (divLeading i : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp (leadingOp i) =
      ContinuousLinearMap.id ℂ_[p] _ := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, leadingOp_monomial,
    map_sub, divLeading_monomial, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero, Finset.sum_range_succ]
  have hlast : stepIdx i (v + Pi.single i.castSucc 1) (v i.castSucc) = v := by
    ext j; simp only [stepIdx, Pi.add_apply]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; simp
    · simp [h1]
  have hrest : (∑ b ∈ Finset.range (v i.castSucc),
      (DworkSpace.monomial (stepIdx i (v + Pi.single i.castSucc 1) b) 1 :
        DworkSpace p (m + 1) ρ)) =
      ∑ b ∈ Finset.range (v i.castSucc),
        DworkSpace.monomial (stepIdx i (v + Pi.single (Fin.last m) 1) b) 1 := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hblt : b < v i.castSucc := Finset.mem_range.mp hb
    congr 1; ext j; simp only [stepIdx, Pi.add_apply]
    split_ifs with h1 h2
    · rfl
    · simp only [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]; omega
    · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  rw [hlast, hrest, add_sub_cancel_left]

lemma divLeading_comp_leadingOp_ne {i j : Fin m} (hij : i ≠ j) :
    (divLeading i : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp (leadingOp j) =
      (leadingOp j).comp (divLeading i) := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  have hne : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective m).ne hij
  simp only [ContinuousLinearMap.comp_apply, leadingOp_monomial, map_sub, divLeading_monomial,
    map_sum, Pi.add_apply, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
    add_zero, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; ext l; simp only [stepIdx, Pi.add_apply]
    split_ifs with h1 h2
    · subst h1; simp [Pi.single_eq_of_ne hne]
    · subst h2; simp [Pi.single_eq_of_ne hne]
    · rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; ext l; simp only [stepIdx, Pi.add_apply]
    split_ifs with h1 h2
    · subst h1; simp
    · subst h2; simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
        add_zero]; omega
    · simp [h2]

lemma substPrefix_comp_leadingOp_divLeading (i : Fin m) :
    (substPrefix i.val : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp
        ((leadingOp i).comp (divLeading i)) =
      substPrefix i.val - substPrefix (i.val + 1) := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    divLeading_monomial, map_sum (leadingOp i), leadingOp_monomial]
  have htel : (∑ b ∈ Finset.range (v i.castSucc),
      ((DworkSpace.monomial (stepIdx i v b + Pi.single i.castSucc 1) 1 : DworkSpace p (m + 1) ρ) -
        DworkSpace.monomial (stepIdx i v b + Pi.single (Fin.last m) 1) 1)) =
      DworkSpace.monomial v 1 - DworkSpace.monomial (fun j =>
        if j = i.castSucc then 0
        else if j = Fin.last m then v (Fin.last m) + v i.castSucc
        else v j) 1 := by
    let g : ℕ → DworkSpace p (m + 1) ρ := fun b =>
      DworkSpace.monomial (fun j =>
        if j = i.castSucc then b
        else if j = Fin.last m then v (Fin.last m) + (v i.castSucc - b)
        else v j) 1
    have hterm : ∀ b ∈ Finset.range (v i.castSucc),
        (DworkSpace.monomial (stepIdx i v b + Pi.single i.castSucc 1) 1 : DworkSpace p (m + 1) ρ) -
          DworkSpace.monomial (stepIdx i v b + Pi.single (Fin.last m) 1) 1 =
        g (b + 1) - g b := fun b hb => by
      have hblt : b < v i.castSucc := Finset.mem_range.mp hb
      congr 1
      · congr 1; ext j; simp only [stepIdx, Pi.add_apply]
        split_ifs with h1 h2
        · subst h1; simp
        · subst h2; simp only [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, add_zero]; omega
        · simp [Pi.single_eq_of_ne h1]
      · congr 1; ext j; simp only [stepIdx, Pi.add_apply]
        split_ifs with h1 h2
        · subst h1; simp
        · subst h2; simp only [Pi.single_eq_same]; omega
        · simp [Pi.single_eq_of_ne h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g (v i.castSucc)]
    congr 1
    dsimp only [g]; congr 1; ext j; split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; simp
    · rfl
  rw [htel, map_sub]
  simp only [substPrefix_monomial]
  congr 2; ext j; simp only [substPrefixIdx]
  have hsum : (∑ l : Fin m with l.val < i.val,
      (if l.castSucc = i.castSucc then 0
        else if l.castSucc = Fin.last m then v (Fin.last m) + v i.castSucc
        else v l.castSucc)) = ∑ l : Fin m with l.val < i.val, v l.castSucc :=
    Finset.sum_congr rfl fun l hl => by
      have hli : l ≠ i := fun h => by
        have := (Finset.mem_filter.mp hl).2; subst h; omega
      simp [Fin.castSucc_injective m |>.ne hli, Fin.castSucc_ne_last l]
  have hfilt : (Finset.univ.filter fun l : Fin m => l.val < i.val + 1) =
      insert i (Finset.univ.filter fun l : Fin m => l.val < i.val) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi_not : i ∉ Finset.univ.filter (fun l : Fin m => l.val < i.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  by_cases hlast : j = Fin.last m
  · subst hlast
    simp only [↓reduceIte, (Fin.castSucc_ne_last i).symm, hsum, hfilt, Finset.sum_insert hi_not]
    omega
  · simp only [hlast, ↓reduceIte]
    by_cases hlt : j.val < i.val
    · have hlt1 : j.val < i.val + 1 := by omega
      simp [hlt, hlt1]
    · by_cases hji : j = i.castSucc
      · subst hji; simp
      · have hlt1 : ¬ j.val < i.val + 1 := fun h => hji (Fin.ext (by simp; omega))
        simp [hlt, hji, hlt1]

/-- Monomial projection index `v ↦ (|v|/(m+1), ..., |v|/(m+1)) + (|v|%(m+1)) e_m`. -/
def projIdx (v : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  (fun _ => totalDeg v / (m + 1)) + Pi.single (Fin.last m) (totalDeg v % (m + 1))

private lemma totalDeg_projIdx (v : Fin (m + 1) → ℕ) : totalDeg (projIdx v) = totalDeg v := by
  unfold totalDeg projIdx
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sum_pi_single_nat]
  exact Nat.div_add_mod (totalDeg v) (m + 1)

/-- Finite-rank leading projection `π₀` mapping `x^v ↦ t^{|v|/(m+1)} x_m^{|v|%(m+1)}`. -/
def leadingProj : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  DworkSpace.mkCLM (fun v => DworkSpace.monomial (projIdx v) 1) 1 zero_le_one fun v => by
    rw [one_mul, DworkSpace.norm_monomial, norm_one, one_mul,
      dworkWeight_eq_of_totalDeg_eq (totalDeg_projIdx v)]

lemma leadingProj_monomial (v : Fin (m + 1) → ℕ) :
    leadingProj (DworkSpace.monomial v 1 : DworkSpace p (m + 1) ρ) =
      DworkSpace.monomial (projIdx v) 1 := by
  simp [leadingProj]

lemma norm_leadingProj_le : ‖(leadingProj : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _)‖ ≤ 1 :=
  DworkSpace.norm_mkCLM_le _ _ _ _

lemma leadingProj_comp_leadingProj :
    (leadingProj : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp leadingProj = leadingProj := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, leadingProj_monomial]
  congr 1; rw [projIdx, totalDeg_projIdx]; rfl

lemma leadingProj_comp_leadingOp (i : Fin m) :
    (leadingProj : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp (leadingOp i) = 0 := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  change leadingProj (leadingOp i (DworkSpace.monomial v 1)) = 0
  rw [leadingOp_monomial, map_sub, leadingProj_monomial, leadingProj_monomial]
  have hdeg : totalDeg (v + Pi.single i.castSucc 1) = totalDeg (v + Pi.single (Fin.last m) 1) := by
    simp only [totalDeg, Pi.add_apply, Finset.sum_add_distrib, sum_pi_single_nat]
  simp [projIdx, hdeg]

lemma substPrefix_m_comp_leadingProj :
    (substPrefix m : DworkSpace p (m + 1) ρ →L[ℂ_[p]] _).comp leadingProj = substPrefix m := by
  refine DworkSpace.clm_eq_of_monomial fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, leadingProj_monomial, substPrefix_monomial]
  have hsm : ∀ u : Fin (m + 1) → ℕ, substPrefixIdx m u = Pi.single (Fin.last m) (totalDeg u) := by
    intro u; ext j; simp only [substPrefixIdx]
    split_ifs with hlast hj
    · subst hlast; rw [Pi.single_eq_same, totalDeg, Fin.sum_univ_castSucc]
      have hall : (Finset.univ.filter fun l : Fin m => l.val < m) = Finset.univ :=
        Finset.filter_true_of_mem fun l _ => l.isLt
      rw [hall]; omega
    · simp [Pi.single_eq_of_ne hlast]
    · exfalso; exact hj (lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun heq => hlast (Fin.ext heq)))
  rw [hsm, hsm, totalDeg_projIdx]

lemma leadingProj_mul_ofTateDisk (a : TateDisk p (dworkRadius p (m + 1) ρ))
    (f : DworkSpace p (m + 1) ρ) :
    leadingProj (DworkSpace.ofTateDisk a * f) = DworkSpace.ofTateDisk a * leadingProj f := by
  have hmon : ∀ k : ℕ, leadingProj (DworkSpace.monomial (fun _ => k) 1 * f) =
      DworkSpace.monomial (fun _ => k) 1 * leadingProj f := fun k => by
    let L₁ : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
      leadingProj.comp (DworkSpace.mulLeftCLM (DworkSpace.monomial (fun _ => k) 1))
    let L₂ : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
      (DworkSpace.mulLeftCLM (DworkSpace.monomial (fun _ => k) 1)).comp leadingProj
    exact congr_arg (fun L => L f) (DworkSpace.clm_eq_of_monomial (L₁ := L₁) (L₂ := L₂) fun v => by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, DworkSpace.mulLeftCLM_apply,
        DworkSpace.monomial_mul_monomial, one_mul, leadingProj_monomial]
      congr 1; ext j
      have hdeg : totalDeg ((fun _ => k) + v) = totalDeg v + k * (m + 1) := by
        simp only [totalDeg, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        change (m + 1) * k + totalDeg v = totalDeg v + k * (m + 1); ring
      simp only [projIdx, hdeg, Nat.add_mul_div_right _ _ (Nat.succ_pos m),
        Nat.add_mul_mod_self_right, Pi.add_apply]
      change totalDeg v / (m + 1) + k +
          Pi.single (M := fun _ => ℕ) (Fin.last m) (totalDeg v % (m + 1)) j =
        k + (totalDeg v / (m + 1) +
          Pi.single (M := fun _ => ℕ) (Fin.last m) (totalDeg v % (m + 1)) j)
      omega)
  have hsum : HasSum (fun k : ℕ => a.coeff k • DworkSpace.monomial (fun _ => k) 1)
      (DworkSpace.ofTateDisk a : DworkSpace p (m + 1) ρ) := by
    let toDisk : WeightedC0 p ℕ (PosReal.pow (dworkRadius p (m + 1) ρ)) →+
        TateDisk p (dworkRadius p (m + 1) ρ) :=
      { toFun := fun w => ⟨w⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h1 : HasSum (fun k : ℕ => (⟨WeightedC0.single k (a.coeff k)⟩ :
        TateDisk p (dworkRadius p (m + 1) ρ))) a :=
      (WeightedC0.hasSum_single a.toWeighted).map toDisk TateDisk.toWeightedIsometry.symm.continuous
    have halg : Continuous (DworkSpace.ofTateDisk (p := p) (n := m + 1) (ρ := ρ)) :=
      (Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, DworkSpace.norm_ofTateDisk]).continuous
    have h2 := h1.map (DworkSpace.ofTateDisk (p := p) (n := m + 1) (ρ := ρ)).toAddMonoidHom halg
    refine h2.congr_fun fun k => ?_
    ext v; simp only [Function.comp_apply, DworkSpace.coeff_smul, DworkSpace.coeff_monomial]
    by_cases hv : v = fun _ => k
    · subst hv; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv), mul_zero]
      by_cases hc : ∀ j : Fin (m + 1), v j = v 0
      · have hne : v 0 ≠ k := fun hk => hv (funext fun j => (hc j).trans hk)
        simp [hc, hne]
      · simp [hc]
  let R : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
    LinearMap.mkContinuous
      { toFun := fun g => g * f
        map_add' := fun _ _ => add_mul _ _ f
        map_smul' := fun c g => by simp }
      ‖f‖ fun g => (norm_mul_le g f).trans_eq (mul_comm _ _)
  let R' : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
    LinearMap.mkContinuous
      { toFun := fun g => g * leadingProj f
        map_add' := fun _ _ => add_mul _ _ _
        map_smul' := fun c g => by simp }
      ‖leadingProj f‖ fun g => (norm_mul_le g _).trans_eq (mul_comm _ _)
  have hs1 : HasSum
      (fun k : ℕ => leadingProj ((a.coeff k • DworkSpace.monomial (fun _ => k) 1) * f))
      (leadingProj (DworkSpace.ofTateDisk a * f)) :=
    hsum.map (leadingProj.comp R).toLinearMap.toAddMonoidHom (leadingProj.comp R).continuous
  have hs2 : HasSum
      (fun k : ℕ => (a.coeff k • DworkSpace.monomial (fun _ => k) 1) * leadingProj f)
      (DworkSpace.ofTateDisk a * leadingProj f) :=
    hsum.map R'.toLinearMap.toAddMonoidHom R'.continuous
  exact hs1.unique (hs2.congr_fun fun k => by simp only [smul_mul_assoc, map_smul, hmon k])

lemma restrict_leadingProj {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (f : DworkSpace p (m + 1) ρ₂) :
    DworkSpace.restrict h (leadingProj f) = leadingProj (DworkSpace.restrict h f) :=
  congr_arg (fun L => L f) (DworkSpace.clm_eq_of_monomial
    (L₁ := (DworkSpace.restrictCLM h).comp leadingProj)
    (L₂ := leadingProj.comp (DworkSpace.restrictCLM h)) fun v => by
      simp [DworkSpace.restrictCLM_apply, leadingProj_monomial])

lemma leadingProj_m_zero :
    (leadingProj : DworkSpace p (0 + 1) ρ →L[ℂ_[p]] _) = ContinuousLinearMap.id ℂ_[p] _ :=
  DworkSpace.clm_eq_of_monomial fun v => by
    rw [leadingProj_monomial, ContinuousLinearMap.id_apply]; congr 1; ext j
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    subst hj; simp [projIdx, totalDeg, Nat.mod_one]

/-- Monomial basis `e_j = x_m^j` (`j : Fin (m + 1)`) of `im(leadingProj)`. -/
def monoBasis (j : Fin (m + 1)) : DworkSpace p (m + 1) ρ :=
  DworkSpace.var (Fin.last m) ^ j.val

@[simp] lemma monoBasis_zero : (monoBasis (0 : Fin (m + 1)) : DworkSpace p (m + 1) ρ) = 1 := by
  simp [monoBasis]

lemma monoBasis_eq_monomial (j : Fin (m + 1)) :
    (monoBasis j : DworkSpace p (m + 1) ρ) = DworkSpace.monomial (Pi.single (Fin.last m) j.val) 1 :=
  DworkSpace.var_pow (Fin.last m) j.val

lemma norm_monoBasis (j : Fin (m + 1)) :
    ‖(monoBasis j : DworkSpace p (m + 1) ρ)‖ = (p : ℝ) ^ (ρ * (j.val : ℝ)) :=
  DworkSpace.norm_var_pow (Fin.last m) j.val

lemma leadingProj_monoBasis (j : Fin (m + 1)) :
    leadingProj (monoBasis j : DworkSpace p (m + 1) ρ) = monoBasis j := by
  rw [monoBasis_eq_monomial, leadingProj_monomial]
  congr 1
  have hdeg : totalDeg (Pi.single (Fin.last m) j.val) = j.val :=
      sum_pi_single_nat (Fin.last m) j.val
  simp only [projIdx, hdeg, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
  ext l; simp

lemma leadingProj_monomial_indicator (j : Fin (m + 1)) :
    leadingProj (DworkSpace.monomial
      (fun l : Fin (m + 1) => if l.val < j.val then 1 else 0) 1 : DworkSpace p (m + 1) ρ) =
    monoBasis j := by
  rw [leadingProj_monomial, monoBasis_eq_monomial]
  congr 1
  have hdeg : totalDeg (fun l : Fin (m + 1) => if l.val < j.val then 1 else 0) = j.val := by
    unfold totalDeg
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter fun l : Fin (m + 1) => l.val < j.val).card =
        (Finset.range j.val).card :=
      Finset.card_bij (fun l _ => l.val)
        (fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
        (fun _ _ _ _ h => Fin.ext h) fun a ha =>
          ⟨⟨a, lt_trans (Finset.mem_range.mp ha) j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
    rw [hbij, Finset.card_range]
  simp only [projIdx, hdeg, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
  ext l; simp

lemma restrict_monoBasis {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (j : Fin (m + 1)) :
    DworkSpace.restrict h (monoBasis j : DworkSpace p (m + 1) ρ₂) = monoBasis j := by
  simp [monoBasis, map_pow]

/-- `j`-th `TateDisk`-coordinate of `leadingProj f` in the monomial basis `(x_m^j)`. -/
def projCoord (j : Fin (m + 1)) :
    DworkSpace p (m + 1) ρ →L[ℂ_[p]] TateDisk p (dworkRadius p (m + 1) ρ) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        TateDisk.ofFun (fun k => (leadingProj f).coeff ((fun _ => k) +
            Pi.single (Fin.last m) j.val))
          <| by
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
          have hinj : Function.Injective (fun k : ℕ => (fun _ : Fin (m + 1) => k) +
              Pi.single (Fin.last m) j.val) := fun k₁ k₂ h => by
            have := congr_fun h (Fin.last m); simp only [Pi.add_apply, Pi.single_eq_same] at this
            omega
          have ht : Filter.Tendsto (fun k : ℕ =>
              ‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
                (dworkWeight p (m + 1) ρ ((fun _ => k) + Pi.single (Fin.last m) j.val)).val)
              Filter.atTop (nhds 0) := by
            rw [← Nat.cofinite_eq_atTop]
            exact (DworkSpace.tendsto_coeff_zero (leadingProj f)).comp hinj.tendsto_cofinite
          have hmul : Filter.Tendsto (fun k : ℕ =>
              (‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
                (dworkWeight p (m + 1) ρ ((fun _ => k) + Pi.single (Fin.last m) j.val)).val) *
                (p : ℝ) ^ (-(ρ * (j.val : ℝ)))) Filter.atTop (nhds 0) := by
            simpa only [zero_mul] using ht.mul_const ((p : ℝ) ^ (-(ρ * (j.val : ℝ))))
          refine hmul.congr fun k => ?_
          rw [dworkWeight_add, dworkWeight_const, PosReal.pow_val, dworkWeight_single]
          have hcancel : (p : ℝ) ^ (ρ * (j.val : ℝ)) * (p : ℝ) ^ (-(ρ * (j.val : ℝ))) = 1 := by
            rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
          calc ‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
                  ((dworkRadius p (m + 1) ρ).val ^ k * (p : ℝ) ^ (ρ * (j.val : ℝ))) *
                  (p : ℝ) ^ (-(ρ * (j.val : ℝ)))
              = ‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
                  (dworkRadius p (m + 1) ρ).val ^ k *
                  ((p : ℝ) ^ (ρ * (j.val : ℝ)) * (p : ℝ) ^ (-(ρ * (j.val : ℝ)))) := by ring
            _ = _ := by rw [hcancel, mul_one]
      map_add' := fun _ _ => TateDisk.ext fun _ => by simp
      map_smul' := fun _ _ => TateDisk.ext fun _ => by simp }
    ((p : ℝ) ^ (-(ρ * (j.val : ℝ)))) fun f => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      refine (TateDisk.norm_le_iff (by positivity)).mpr fun k => ?_
      have hterm := (DworkSpace.term_le_norm (leadingProj f)
        ((fun _ => k) + Pi.single (Fin.last m) j.val)).trans
        ((leadingProj.le_opNorm f).trans (mul_le_mul_of_nonneg_right norm_leadingProj_le
          (norm_nonneg f)))
      rw [one_mul, dworkWeight_add, dworkWeight_const, PosReal.pow_val, dworkWeight_single] at hterm
      have hcancel : (p : ℝ) ^ (ρ * (j.val : ℝ)) * (p : ℝ) ^ (-(ρ * (j.val : ℝ))) = 1 := by
        rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
      calc ‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
              (dworkRadius p (m + 1) ρ).val ^ k
          = (‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
              ((dworkRadius p (m + 1) ρ).val ^ k * (p : ℝ) ^ (ρ * (j.val : ℝ)))) *
              (p : ℝ) ^ (-(ρ * (j.val : ℝ))) := by
              calc ‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
                      (dworkRadius p (m + 1) ρ).val ^ k
                  = ‖(leadingProj f).coeff ((fun _ => k) + Pi.single (Fin.last m) j.val)‖ *
                      (dworkRadius p (m + 1) ρ).val ^ k *
                      ((p : ℝ) ^ (ρ * (j.val : ℝ)) * (p : ℝ) ^ (-(ρ * (j.val : ℝ)))) := by
                      rw [hcancel, mul_one]
                _ = _ := by ring
        _ ≤ ‖f‖ * (p : ℝ) ^ (-(ρ * (j.val : ℝ))) :=
              mul_le_mul_of_nonneg_right hterm (by positivity)
        _ = (p : ℝ) ^ (-(ρ * (j.val : ℝ))) * ‖f‖ := mul_comm _ _

lemma norm_projCoord_mul_le (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ρ) :
    ‖projCoord j f‖ * (p : ℝ) ^ (ρ * (j.val : ℝ)) ≤ ‖leadingProj f‖ := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (ρ * (j.val : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  rw [← le_div_iff₀ hpos]
  refine (TateDisk.norm_le_iff (div_nonneg (norm_nonneg _) hpos.le)).mpr fun k => ?_
  rw [le_div_iff₀ hpos, mul_assoc]
  have hterm := DworkSpace.term_le_norm (leadingProj f) ((fun _ => k) +
      Pi.single (Fin.last m) j.val)
  rw [dworkWeight_add, dworkWeight_const, PosReal.pow_val, dworkWeight_single] at hterm
  exact hterm

lemma norm_projCoord_mul_le_norm (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ρ) :
    ‖projCoord j f‖ * (p : ℝ) ^ (ρ * (j.val : ℝ)) ≤ ‖f‖ :=
  (norm_projCoord_mul_le j f).trans
    ((leadingProj.le_opNorm f).trans
      ((mul_le_mul_of_nonneg_right norm_leadingProj_le (norm_nonneg f)).trans_eq (one_mul _)))

private lemma projIdx_eq_iff (k q : ℕ) (j r : Fin (m + 1)) :
    ((fun _ : Fin (m + 1) => k) + Pi.single (Fin.last m) j.val =
      (fun _ : Fin (m + 1) => q) + Pi.single (Fin.last m) r.val) ↔ k = q ∧ j = r := by
  constructor
  · intro heq
    have hdeg : (m + 1) * k + j.val = (m + 1) * q + r.val := by
      have h := congr_arg totalDeg heq
      simp only [totalDeg, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_pi_single_nat] at h
      exact h
    have hk : k = q := by
      have h1 := congr_arg (· / (m + 1)) hdeg
      rw [Nat.mul_add_div (Nat.succ_pos m), Nat.mul_add_div (Nat.succ_pos m),
        Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt r.isLt, add_zero, add_zero] at h1
      exact h1
    refine ⟨hk, Fin.ext ?_⟩
    subst hk; omega
  · rintro ⟨rfl, rfl⟩; rfl

lemma leadingProj_eq_sum_monoBasis (f : DworkSpace p (m + 1) ρ) :
    leadingProj f = ∑ j : Fin (m + 1), DworkSpace.ofTateDisk (projCoord j f) * monoBasis j := by
  let ofDiskCLM : TateDisk p (dworkRadius p (m + 1) ρ) →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
    LinearMap.mkContinuous (DworkSpace.ofTateDisk (p := p) (n := m + 1) (ρ := ρ)).toLinearMap
      1 fun a => by rw [one_mul]; exact le_of_eq (DworkSpace.norm_ofTateDisk a)
  let L : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
    ∑ j : Fin (m + 1), (DworkSpace.mulLeftCLM (monoBasis j)).comp (ofDiskCLM.comp (projCoord j))
  have hL : ∀ g, L g = ∑ j : Fin (m + 1), DworkSpace.ofTateDisk (projCoord j g) * monoBasis j :=
    fun g => by
      simp only [L, ofDiskCLM, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, DworkSpace.mulLeftCLM_apply, LinearMap.mkContinuous_apply,
        AlgHom.toLinearMap_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← hL f]
  refine congr_arg (fun T => T f)
    (DworkSpace.clm_eq_of_monomial (L₁ := leadingProj) (L₂ := L) fun v => ?_)
  rw [hL, leadingProj_monomial]
  let r₀ : Fin (m + 1) := ⟨totalDeg v % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let q₀ : ℕ := totalDeg v / (m + 1)
  rw [Finset.sum_eq_single r₀]
  · have hcoord : projCoord r₀ (DworkSpace.monomial v 1 : DworkSpace p (m + 1) ρ) =
        TateDisk.T ^ q₀ := TateDisk.ext fun k => by
      simp only [projCoord, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TateDisk.coeff_ofFun, leadingProj_monomial, DworkSpace.coeff_monomial, TateDisk.coeff_T_pow]
      have hiff : ((fun _ : Fin (m + 1) => k) + Pi.single (Fin.last m) r₀.val = projIdx v) ↔
          k = q₀ := by
        simpa [projIdx, q₀, r₀] using projIdx_eq_iff k q₀ r₀ r₀
      by_cases hk : k = q₀
      · subst hk; simp [projIdx, q₀, r₀]
      · simp [hk, mt hiff.mp hk]
    rw [hcoord, map_pow, DworkSpace.ofTateDisk_T, DworkSpace.tElem_pow, monoBasis_eq_monomial,
      DworkSpace.monomial_mul_monomial, one_mul]; rfl
  · intro j _ hne
    have h0 : projCoord j (DworkSpace.monomial v 1 : DworkSpace p (m + 1) ρ) = 0 :=
      TateDisk.ext fun k => by
        simp only [projCoord, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TateDisk.coeff_ofFun, leadingProj_monomial, DworkSpace.coeff_monomial,
          TateDisk.coeff_zero]
        have hne' : (fun _ : Fin (m + 1) => k) + Pi.single (Fin.last m) j.val ≠ projIdx v :=
          fun h => hne ((projIdx_eq_iff k q₀ j r₀).mp h).2
        simp [hne']
    rw [h0, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ r₀) h

lemma projCoord_ofTateDisk_mul_monoBasis (a : TateDisk p (dworkRadius p (m + 1) ρ))
    (i j : Fin (m + 1)) :
    projCoord i (DworkSpace.ofTateDisk a * monoBasis j) = if i = j then a else 0 := by
  ext k
  simp only [projCoord, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    TateDisk.coeff_ofFun, leadingProj_mul_ofTateDisk, leadingProj_monoBasis]
  rw [mul_comm, monoBasis_eq_monomial, DworkSpace.coeff_mul]
  set v : Fin (m + 1) → ℕ := (fun _ => k) + Pi.single (Fin.last m) i.val
  set e : Fin (m + 1) → ℕ := Pi.single (Fin.last m) j.val
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single e]
    · have hsub : v - e = fun _ => k := by ext l; simp [v, e]
      simp [e, hsub]
    · intro u _ hu; simp [DworkSpace.coeff_monomial_ne hu]
    · exact fun hnot => absurd (mem_multiIic.mpr fun l => by
        simp only [v, e, Pi.add_apply]; exact Nat.le_add_left _ _) hnot
  · simp only [hij, ↓reduceIte, TateDisk.coeff_zero]
    refine Finset.sum_eq_zero fun u hu => ?_
    by_cases huj : u = e
    · subst huj
      have hnotconst : ¬ ∀ l : Fin (m + 1), (v - e) l = (v - e) 0 := fun hc => by
        set q := (v - e) 0
        have hle := mem_multiIic.mp hu
        have hveq : v = (fun _ => q) + e := by
          ext l; have h1 : (v - e) l = q := hc l; have h2 : e l ≤ v l := hle l
          simp only [Pi.sub_apply] at h1; simp only [Pi.add_apply]; omega
        exact hij ((projIdx_eq_iff k q i j).mp hveq).2
      rw [DworkSpace.coeff_ofTateDisk, ite_eq_right_iff.mpr (fun hc => absurd hc hnotconst),
        mul_zero]
    · simp [DworkSpace.coeff_monomial_ne huj]

lemma projCoord_leadingProj (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ρ) :
    projCoord j (leadingProj f) = projCoord j f :=
  TateDisk.ext fun _ => by
    have hpp : leadingProj (leadingProj f) = leadingProj f :=
      congr_arg (fun L => L f) leadingProj_comp_leadingProj
    simp only [projCoord, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      TateDisk.coeff_ofFun, hpp]

lemma projCoord_mul_ofTateDisk (j : Fin (m + 1)) (a : TateDisk p (dworkRadius p (m + 1) ρ))
    (f : DworkSpace p (m + 1) ρ) :
    projCoord j (DworkSpace.ofTateDisk a * f) = a * projCoord j f := by
  have h1 : leadingProj (DworkSpace.ofTateDisk a * f) =
      ∑ l : Fin (m + 1), DworkSpace.ofTateDisk (a * projCoord l f) * monoBasis l := by
    rw [leadingProj_mul_ofTateDisk, leadingProj_eq_sum_monoBasis f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_assoc]
  rw [← projCoord_leadingProj, h1, map_sum, Finset.sum_eq_single j]
  · rw [projCoord_ofTateDisk_mul_monoBasis]; simp
  · intro l _ hlj; rw [projCoord_ofTateDisk_mul_monoBasis]; simp [hlj.symm]
  · exact fun h => absurd (Finset.mem_univ j) h

/-! ### Explicit Leading Koszul Homotopy `s₀` and `s̃₀` -/

/-- Smallest index `i : Fin m` outside `S` (when `S.card = r < m`). -/
def minCompl {r : ℕ} (S : KoszulIdx m r) (hr : r < m) : Fin m :=
  (Finset.univ \ S.val).min' <| by
    rw [← Finset.ne_empty_iff_nonempty]; intro he
    have hsub : Finset.univ ⊆ S.val := Finset.sdiff_eq_empty_iff_subset.mp he
    have hcard : m ≤ r := by
      calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
        _ ≤ S.val.card := Finset.card_le_card hsub
        _ = r := S.property
    omega

private lemma minCompl_notMem {r : ℕ} (S : KoszulIdx m r) (hr : r < m) :
    minCompl S hr ∉ S.val :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

private lemma lt_minCompl_mem {r : ℕ} (S : KoszulIdx m r) (hr : r < m) {j : Fin m}
    (hj : j < minCompl S hr) : j ∈ S.val := by
  by_contra hnot
  exact (not_le_of_gt hj) (Finset.min'_le _ j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩))

private lemma minCompl_eq_of {r : ℕ} (S : KoszulIdx m r) (hr : r < m) (i : Fin m)
    (hi : i ∉ S.val) (hlt : ∀ j < i, j ∈ S.val) : minCompl S hr = i := by
  refine le_antisymm
    (Finset.min'_le _ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)) ?_
  by_contra hlt'
  exact minCompl_notMem S hr (hlt _ (lt_of_not_ge hlt'))

lemma koszulSign_eq_val_of_forall_lt {S : Finset (Fin m)} {i : Fin m}
    (hlt : ∀ j < i, j ∈ S) : koszulSign S i = i.val := by
  unfold koszulSign
  have heq : S.filter (· < i) = Finset.univ.filter (· < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hlt j h, h⟩⟩
  rw [heq]
  have hbij : (Finset.univ.filter (· < i)).card = (Finset.range i.val).card :=
    Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_range.mpr
        (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h) fun a ha =>
        ⟨⟨a, lt_trans (Finset.mem_range.mp ha) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Raw leading Koszul homotopy `s₀` (single term per coordinate `S` via `minCompl S`). -/
def leadingHomotopyRaw (r : ℕ) :
    KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] KoszulSpace p m ρ r :=
  if hr : r < m then
    LinearMap.mkContinuous
      { toFun := fun ω S =>
          let i₀ := minCompl S hr
          (-1 : ℂ_[p]) ^ i₀.val • substPrefix i₀.val (divLeading i₀
            (ω ⟨insert i₀ S.val, by rw [Finset.card_insert_of_notMem
                (minCompl_notMem S hr), S.property]⟩))
        map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, map_add, smul_add]
        map_smul' := fun c _ => funext fun _ => by
          simp only [Pi.smul_apply, map_smul, smul_comm c, RingHom.id_apply] }
      ((p : ℝ) ^ (-ρ)) fun ω => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg p) _) (norm_nonneg ω))).mpr fun S => ?_
        set i₀ := minCompl S hr
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        calc ‖substPrefix i₀.val (divLeading i₀ (ω _))‖
            ≤ ‖substPrefix i₀.val‖ * ‖divLeading i₀ (ω _)‖ := (substPrefix i₀.val).le_opNorm _
          _ ≤ 1 * ((p : ℝ) ^ (-ρ) * ‖ω _‖) :=
              mul_le_mul (norm_substPrefix_le i₀.val)
                (((divLeading i₀).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (norm_divLeading_le i₀) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ ≤ (p : ℝ) ^ (-ρ) * ‖ω‖ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ω _)
                (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  else 0

lemma norm_leadingHomotopyRaw_le (r : ℕ) :
    ‖(leadingHomotopyRaw r : KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] _)‖ ≤ (p : ℝ) ^ (-ρ) := by
  unfold leadingHomotopyRaw
  split_ifs
  · exact LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (Nat.cast_nonneg p) _) _
  · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _

private lemma leadingHomotopyRaw_zero_comp_diff (hm : 0 < m) :
    (leadingHomotopyRaw 0 : KoszulSpace p m ρ 1 →L[ℂ_[p]] _).comp
      (koszulDiff leadingOp 0) = ContinuousLinearMap.id ℂ_[p] _ := by
  refine ContinuousLinearMap.ext fun ω => funext fun S => ?_
  have hS : S.val = ∅ := Finset.card_eq_zero.mp S.property
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, leadingHomotopyRaw, hm,
    ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, koszulDiff_apply]
  set i₀ := minCompl S hm
  have hi0 : i₀.val = 0 := by
    have heq : i₀ = ⟨0, hm⟩ := minCompl_eq_of S hm ⟨0, hm⟩ (by simp [hS]) fun j hj => by
      exfalso; exact Nat.not_lt_zero j.val hj
    simp [heq]
  rw [Finset.sum_eq_single ⟨i₀, Finset.mem_insert_self i₀ S.val⟩]
  · have hsign : koszulSign (insert i₀ S.val) i₀ = 0 := by
      rw [koszulSign_eq_val_of_forall_lt fun j hj => Finset.mem_insert_of_mem
        (lt_minCompl_mem S hm hj), hi0]
    have her : (⟨(insert i₀ S.val).erase i₀, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _),
            Finset.card_insert_of_notMem (minCompl_notMem S hm), S.property]⟩ : KoszulIdx m 0) =
                S :=
      Subtype.ext (Finset.erase_insert (minCompl_notMem S hm))
    rw [hi0, hsign, pow_zero, one_smul, one_smul, her,
      ← ContinuousLinearMap.comp_apply (divLeading i₀), divLeading_comp_leadingOp_self,
      ContinuousLinearMap.id_apply, substPrefix_zero, ContinuousLinearMap.id_apply]
  · intro j _ hj; exfalso; apply hj; apply Subtype.ext
    have hmem := Finset.mem_insert.mp j.property
    simp only [hS, Finset.notMem_empty, or_false] at hmem; exact hmem
  · exact fun h => absurd (Finset.mem_attach _ _) h

private lemma leadingHomotopyRaw_middle_eq {k : ℕ} (hk : k + 1 < m) :
    (koszulDiff (m := m) (ρ := ρ) leadingOp k).comp (leadingHomotopyRaw k) +
      (leadingHomotopyRaw (k + 1)).comp (koszulDiff leadingOp (k + 1)) =
      ContinuousLinearMap.id ℂ_[p] _ := by
  refine ContinuousLinearMap.ext fun ω => funext fun S => ?_
  have hkm : k < m := Nat.lt_of_succ_lt hk
  simp only [FunLike.coe_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Pi.add_apply, koszulDiff_apply, leadingHomotopyRaw, hkm, hk,
    ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    Finset.smul_sum]
  set i₀ := minCompl S hk
  have hi₀_not : i₀ ∉ S.val := minCompl_notMem S hk
  let T : KoszulIdx m (k + 2) :=
      ⟨insert i₀ S.val, by rw [Finset.card_insert_of_notMem hi₀_not, S.property]⟩
  have h2_split :
      (∑ j ∈ T.val.attach,
        (-1 : ℂ_[p]) ^ i₀.val • substPrefix i₀.val (divLeading i₀
          ((-1 : ℂ_[p]) ^ koszulSign T.val j.val •
            leadingOp j.val (ω ⟨T.val.erase j.val, by
              rw [Finset.card_erase_of_mem j.property, T.property]; rfl⟩)))) =
      substPrefix i₀.val (ω S) +
      ∑ j ∈ S.val.attach,
        (-1 : ℂ_[p]) ^ (i₀.val + koszulSign T.val j.val) •
          substPrefix i₀.val (divLeading i₀ (leadingOp j.val
            (ω ⟨T.val.erase j.val, by
              rw [Finset.card_erase_of_mem
                  (Finset.mem_insert_of_mem j.property), T.property]; rfl⟩))) := by
    have heq1 : (∑ j ∈ T.val.attach,
        (-1 : ℂ_[p]) ^ i₀.val • substPrefix i₀.val (divLeading i₀
          ((-1 : ℂ_[p]) ^ koszulSign T.val j.val •
            leadingOp j.val (ω ⟨T.val.erase j.val, by
              rw [Finset.card_erase_of_mem j.property, T.property]; rfl⟩)))) =
        ∑ j ∈ T.val, if hj : j ∈ T.val then
        (-1 : ℂ_[p]) ^ i₀.val • substPrefix i₀.val (divLeading i₀
          ((-1 : ℂ_[p]) ^ koszulSign T.val j •
            leadingOp j (ω ⟨T.val.erase j, by rw [Finset.card_erase_of_mem hj, T.property]; rfl⟩)))
        else 0 := by
      rw [← Finset.sum_attach T.val]
      refine Finset.sum_congr rfl fun j _ => by simp [j.property]
    rw [heq1]
    change (∑ j ∈ insert i₀ S.val, _) = _
    rw [Finset.sum_insert hi₀_not]
    congr 1
    · have hi0_in : i₀ ∈ T.val := Finset.mem_insert_self i₀ S.val
      rw [dite_eq_left hi0_in, map_smul, map_smul, smul_smul, ← pow_add]
      have hsign : koszulSign T.val i₀ = i₀.val :=
        koszulSign_eq_val_of_forall_lt fun l hl =>
          Finset.mem_insert_of_mem (lt_minCompl_mem S hk hl)
      have her : (⟨T.val.erase i₀, by rw [Finset.card_erase_of_mem hi0_in, T.property]; rfl⟩ :
          KoszulIdx m (k + 1)) = S := Subtype.ext (Finset.erase_insert hi₀_not)
      rw [hsign, show i₀.val + i₀.val =
          2 * i₀.val by omega, pow_mul, neg_one_sq, one_pow, one_smul, her,
        ← ContinuousLinearMap.comp_apply (divLeading i₀), divLeading_comp_leadingOp_self,
        ContinuousLinearMap.id_apply]
    · rw [← Finset.sum_attach S.val]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjT : j.val ∈ T.val := Finset.mem_insert_of_mem j.property
      rw [dite_eq_left hjT, map_smul, map_smul, smul_smul, pow_add]
  rw [h2_split, ← add_assoc, add_comm (∑ j ∈ S.val.attach, _), add_assoc, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ S.val.attach,
      ((-1 : ℂ_[p]) ^ koszulSign S.val j.val • leadingOp j.val
        ((-1 : ℂ_[p]) ^ (minCompl ⟨S.val.erase j.val, by
            rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm).val •
          substPrefix (minCompl ⟨S.val.erase j.val, by
              rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm).val
            (divLeading (minCompl ⟨S.val.erase j.val, by
                rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm)
              (ω ⟨insert (minCompl ⟨S.val.erase j.val, by
                  rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm)
                  (S.val.erase j.val), by
                rw [Finset.card_insert_of_notMem (minCompl_notMem _ hkm),
                  Finset.card_erase_of_mem j.property, S.property]; rfl⟩))) +
       (-1 : ℂ_[p]) ^ (i₀.val + koszulSign T.val j.val) •
        substPrefix i₀.val (divLeading i₀ (leadingOp j.val
          (ω ⟨T.val.erase j.val, by
            rw [Finset.card_erase_of_mem
                (Finset.mem_insert_of_mem j.property), T.property]; rfl⟩)))) =
      if j.val < i₀ then substPrefix j.val.val (ω S) - substPrefix (j.val.val +
          1) (ω S) else 0 := by
    intro j _
    have hjne : j.val ≠ i₀ := fun heq => hi₀_not (heq ▸ j.property)
    set Sj : KoszulIdx m k :=
        ⟨S.val.erase j.val, by rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      have hmin : minCompl Sj hkm = j.val := minCompl_eq_of Sj hkm j.val (Finset.notMem_erase _ _)
        fun l hl => Finset.mem_erase.mpr ⟨hl.ne, lt_minCompl_mem S hk (hl.trans hlt)⟩
      have h2zero : ∀ f : DworkSpace p (m + 1) ρ,
          substPrefix i₀.val (divLeading i₀ (leadingOp j.val f)) = 0 := fun f => by
        rw [← ContinuousLinearMap.comp_apply (divLeading i₀),
          divLeading_comp_leadingOp_ne hjne.symm, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.comp_apply (substPrefix i₀.val),
          substPrefix_comp_leadingOp_of_lt hlt]; rfl
      rw [h2zero, smul_zero, add_zero]
      have hins : (⟨insert (minCompl Sj hkm) (S.val.erase j.val), by
            rw [Finset.card_insert_of_notMem (minCompl_notMem Sj hkm),
              Finset.card_erase_of_mem j.property, S.property]; rfl⟩ : KoszulIdx m (k + 1)) = S :=
        Subtype.ext (by change insert (minCompl Sj hkm) (S.val.erase j.val) = S.val
                        rw [hmin, Finset.insert_erase j.property])
      have hsign : koszulSign S.val j.val = j.val.val :=
        koszulSign_eq_val_of_forall_lt fun l hl => lt_minCompl_mem S hk (hl.trans hlt)
      rw [hins, hmin, hsign, map_smul, smul_smul, ← pow_add,
        show j.val.val + j.val.val = 2 * j.val.val by omega, pow_mul, neg_one_sq, one_pow, one_smul,
        ← ContinuousLinearMap.comp_apply
            (leadingOp j.val), ← substPrefix_comp_leadingOp_of_ge le_rfl,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (leadingOp j.val),
        ← ContinuousLinearMap.comp_apply (substPrefix j.val.val),
        substPrefix_comp_leadingOp_divLeading]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt_of_gt hgt))]
      have hmin : minCompl Sj hkm = i₀ := minCompl_eq_of Sj hkm i₀
        (fun h => hi₀_not (Finset.mem_of_mem_erase h)) fun l hl =>
          Finset.mem_erase.mpr ⟨(hl.trans hgt).ne, lt_minCompl_mem S hk hl⟩
      have hins : (⟨insert (minCompl Sj hkm) (S.val.erase j.val), by
            rw [Finset.card_insert_of_notMem (minCompl_notMem Sj hkm),
              Finset.card_erase_of_mem j.property, S.property]; rfl⟩ : KoszulIdx m (k + 1)) =
          ⟨T.val.erase j.val, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem j.property), T.property]; rfl⟩ :=
        Subtype.ext (by change insert (minCompl Sj hkm) (S.val.erase j.val) =
            (insert i₀ S.val).erase j.val
                        rw [hmin]; exact (Finset.erase_insert_of_ne hjne.symm).symm)
      have hsign : koszulSign T.val j.val = koszulSign S.val j.val + 1 :=
        koszulSign_insert_of_gt hi₀_not hgt
      have hop : ∀ f : DworkSpace p (m + 1) ρ,
          leadingOp j.val (substPrefix i₀.val (divLeading i₀ f)) =
            substPrefix i₀.val (divLeading i₀ (leadingOp j.val f)) := fun f => by
        rw [← ContinuousLinearMap.comp_apply (leadingOp j.val),
          ← substPrefix_comp_leadingOp_of_ge hgt.le, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.comp_apply (leadingOp j.val),
          ← divLeading_comp_leadingOp_ne hjne.symm, ContinuousLinearMap.comp_apply]
      rw [hins, hmin, map_smul, smul_smul, ← pow_add, hop, hsign,
        show i₀.val + (koszulSign S.val j.val + 1) = (koszulSign S.val j.val + i₀.val) + 1 by omega,
        pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  rw [Finset.sum_congr rfl hterm]
  have htel : (∑ j ∈ S.val.attach,
      if j.val < i₀ then substPrefix j.val.val (ω S) - substPrefix (j.val.val + 1) (ω S) else 0) =
      ∑ a ∈ Finset.range i₀.val, (substPrefix a (ω S) - substPrefix (a + 1) (ω S)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j.val.val) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Subtype.ext (Fin.ext h)
    · intro a ha
      have hal : a < i₀.val := Finset.mem_range.mp ha
      exact ⟨⟨⟨a, lt_trans hal i₀.isLt⟩, lt_minCompl_mem S hk hal⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hal⟩, rfl⟩
    · intro _ _; rfl
  rw [htel, Finset.sum_range_sub' (fun a => substPrefix a (ω S)) i₀.val,
    substPrefix_zero, ContinuousLinearMap.id_apply, add_sub_cancel]

private lemma leadingHomotopyRaw_top_eq {k : ℕ} (hk : k + 1 = m) :
    ∀ ω : KoszulSpace p m ρ (k + 1),
      koszulDiff leadingOp k (leadingHomotopyRaw k ω) =
        fun S => ω S - substPrefix m (ω S) := by
  intro ω; funext S
  have hkm : k < m := by omega
  have hSuniv : S.val = Finset.univ := Finset.eq_univ_of_card S.val (by simp [S.property, hk])
  simp only [koszulDiff_apply, leadingHomotopyRaw, hkm, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ j ∈ S.val.attach,
      (-1 : ℂ_[p]) ^ koszulSign S.val j.val • leadingOp j.val
        ((-1 : ℂ_[p]) ^ (minCompl ⟨S.val.erase j.val, by
            rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm).val •
          substPrefix (minCompl ⟨S.val.erase j.val, by
              rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm).val
            (divLeading (minCompl ⟨S.val.erase j.val, by
                rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm)
              (ω ⟨insert (minCompl ⟨S.val.erase j.val, by
                  rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩ hkm)
                  (S.val.erase j.val), by
                rw [Finset.card_insert_of_notMem (minCompl_notMem _ hkm),
                  Finset.card_erase_of_mem j.property, S.property]; rfl⟩))) =
      substPrefix j.val.val (ω S) - substPrefix (j.val.val + 1) (ω S) := by
    intro j _
    set Sj : KoszulIdx m k :=
        ⟨S.val.erase j.val, by rw [Finset.card_erase_of_mem j.property, S.property]; rfl⟩
    have hmin : minCompl Sj hkm = j.val := minCompl_eq_of Sj hkm j.val (Finset.notMem_erase _ _)
      fun l hl => Finset.mem_erase.mpr ⟨hl.ne, hSuniv.symm ▸ Finset.mem_univ l⟩
    have hins : (⟨insert (minCompl Sj hkm) (S.val.erase j.val), by
          rw [Finset.card_insert_of_notMem (minCompl_notMem Sj hkm),
            Finset.card_erase_of_mem j.property, S.property]; rfl⟩ : KoszulIdx m (k + 1)) = S :=
      Subtype.ext (by change insert (minCompl Sj hkm) (S.val.erase j.val) = S.val
                      rw [hmin, Finset.insert_erase j.property])
    have hsign : koszulSign S.val j.val = j.val.val :=
      koszulSign_eq_val_of_forall_lt fun l _ => hSuniv.symm ▸ Finset.mem_univ l
    rw [hins, hmin, hsign, map_smul, smul_smul, ← pow_add,
      show j.val.val + j.val.val = 2 * j.val.val by omega, pow_mul, neg_one_sq, one_pow, one_smul,
      ← ContinuousLinearMap.comp_apply (leadingOp j.val), ← substPrefix_comp_leadingOp_of_ge le_rfl,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (leadingOp j.val),
      ← ContinuousLinearMap.comp_apply (substPrefix j.val.val),
      substPrefix_comp_leadingOp_divLeading]; rfl
  rw [Finset.sum_congr rfl hterm]
  have htel : (∑ j ∈ S.val.attach, (substPrefix j.val.val (ω S) - substPrefix (j.val.val +
      1) (ω S))) =
      ∑ a ∈ Finset.range m, (substPrefix a (ω S) - substPrefix (a + 1) (ω S)) := by
    refine Finset.sum_bij (fun j _ => j.val.val) (fun j _ => Finset.mem_range.mpr j.val.isLt)
      (fun _ _ _ _ h => Subtype.ext (Fin.ext h))
      (fun a ha => ⟨⟨⟨a, Finset.mem_range.mp ha⟩, hSuniv.symm ▸ Finset.mem_univ _⟩,
        Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
  rw [htel, Finset.sum_range_sub' (fun a => substPrefix a (ω S)) m,
    substPrefix_zero, ContinuousLinearMap.id_apply]

/-- Projection `id - π₀` on top degree `r = m` and `id` in all other degrees. -/
def topIdSubProj (r : ℕ) : KoszulSpace p m ρ r →L[ℂ_[p]] KoszulSpace p m ρ r :=
  if r = m then
    LinearMap.mkContinuous
      { toFun := fun ω S => ω S - leadingProj (ω S)
        map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, map_add]; abel
        map_smul' := fun _ _ => funext fun _ => by
          simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply] }
      1 fun ω => by
        change ‖fun S => ω S - leadingProj (ω S)‖ ≤ 1 * ‖ω‖
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg ω)).mpr fun S => ?_
        rw [sub_eq_add_neg]
        refine (DworkSpace.norm_add_le_max (ω S) (-leadingProj (ω S))).trans (max_le
          (norm_le_pi_norm ω S) ?_)
        rw [norm_neg]
        exact (leadingProj.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm_leadingProj_le
          (norm_nonneg _)).trans (by rw [one_mul]; exact norm_le_pi_norm ω S))
  else ContinuousLinearMap.id ℂ_[p] _

/-- Componentwise `π₀` on `KoszulSpace p m ρ r`. -/
def koszulLeadingProj (r : ℕ) : KoszulSpace p m ρ r →L[ℂ_[p]] KoszulSpace p m ρ r :=
  ContinuousLinearMap.pi fun S => leadingProj.comp (ContinuousLinearMap.proj (R := ℂ_[p]) S)

@[simp] lemma koszulLeadingProj_apply (r : ℕ) (ω : KoszulSpace p m ρ r) (S : KoszulIdx m r) :
    koszulLeadingProj r ω S = leadingProj (ω S) := rfl

/-- Final leading Koszul homotopy `s̃₀` satisfying `d₀ s̃₀ = id - π₀` in top degree and
`s̃₀ ∘ π₀ = 0`. -/
def leadingHomotopy (r : ℕ) : KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] KoszulSpace p m ρ r :=
  (leadingHomotopyRaw r).comp (topIdSubProj (r + 1))

lemma norm_leadingHomotopy_le (r : ℕ) :
    ‖(leadingHomotopy r : KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] _)‖ ≤ (p : ℝ) ^ (-ρ) := by
  have hsub : ‖(topIdSubProj (r + 1) : KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] _)‖ ≤ 1 := by
    unfold topIdSubProj; split_ifs
    · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · exact ContinuousLinearMap.norm_id_le
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (norm_leadingHomotopyRaw_le r) hsub (norm_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)).trans_eq (mul_one _))

lemma koszulLeadingProj_comp_diff_leading (r : ℕ) :
    (koszulLeadingProj (p := p) (m := m) (ρ := ρ) (r + 1)).comp (koszulDiff leadingOp r) = 0 := by
  refine ContinuousLinearMap.ext fun ω => funext fun T => ?_
  change koszulLeadingProj (r + 1) (koszulDiff leadingOp r ω) T = 0
  simp only [koszulLeadingProj_apply, koszulDiff_apply, map_sum, map_smul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : leadingProj (leadingOp i.val
      (ω ⟨T.val.erase i.val, by rw [Finset.card_erase_of_mem i.property, T.property]; rfl⟩)) = 0 :=
    congr_arg (fun L => L
        (ω ⟨T.val.erase i.val, by rw [Finset.card_erase_of_mem i.property, T.property]; rfl⟩))
      (leadingProj_comp_leadingOp i.val)
  rw [h0, smul_zero]

private lemma topIdSubProj_comp_diff_leading (r : ℕ) :
    (topIdSubProj (p := p) (m := m) (ρ := ρ) (r + 1)).comp (koszulDiff leadingOp r) =
      koszulDiff leadingOp r := by
  unfold topIdSubProj; split_ifs with h
  · refine ContinuousLinearMap.ext fun ω => funext fun T => ?_
    have h0 := congr_fun (congr_arg (fun L => L ω)
      (koszulLeadingProj_comp_diff_leading (p := p) (m := m) (ρ := ρ) r)) T
    change koszulDiff leadingOp r ω T - leadingProj (koszulDiff leadingOp r ω T) =
      koszulDiff leadingOp r ω T
    have h0' : leadingProj (koszulDiff leadingOp r ω T) = 0 := h0
    rw [h0', sub_zero]
  · exact ContinuousLinearMap.id_comp _

lemma leadingHomotopy_zero_comp_diff (hm : 0 < m) :
    (leadingHomotopy 0 : KoszulSpace p m ρ 1 →L[ℂ_[p]] _).comp
      (koszulDiff leadingOp 0) = ContinuousLinearMap.id ℂ_[p] _ := by
  rw [leadingHomotopy, ContinuousLinearMap.comp_assoc, topIdSubProj_comp_diff_leading]
  exact leadingHomotopyRaw_zero_comp_diff hm

lemma leadingHomotopy_middle_eq {k : ℕ} (hk : k + 1 < m) :
    (koszulDiff (p := p) (m := m) (ρ := ρ) leadingOp k).comp (leadingHomotopy k) +
      (leadingHomotopy (k + 1)).comp (koszulDiff leadingOp (k + 1)) =
      ContinuousLinearMap.id ℂ_[p] _ := by
  have hk_ne : k + 1 ≠ m := Nat.ne_of_lt hk
  have htop_id : (topIdSubProj (k + 1) : KoszulSpace p m ρ (k + 1) →L[ℂ_[p]] _) =
      ContinuousLinearMap.id ℂ_[p] _ := by simp [topIdSubProj, hk_ne]
  rw [leadingHomotopy, leadingHomotopy, htop_id, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_assoc, topIdSubProj_comp_diff_leading]
  exact leadingHomotopyRaw_middle_eq hk

lemma leadingHomotopy_top_eq {k : ℕ} (hk : k + 1 = m) :
    (koszulDiff (p := p) (m := m) (ρ := ρ) leadingOp k).comp (leadingHomotopy k) =
      ContinuousLinearMap.id ℂ_[p] _ - koszulLeadingProj (k + 1) := by
  refine ContinuousLinearMap.ext fun ω => funext fun S => ?_
  rw [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, Pi.sub_apply, koszulLeadingProj_apply]
  change koszulDiff leadingOp k (leadingHomotopyRaw k (topIdSubProj (k + 1) ω)) S =
    ω S - leadingProj (ω S)
  rw [leadingHomotopyRaw_top_eq hk]
  dsimp only
  have hsub : topIdSubProj (k + 1) ω S = ω S - leadingProj (ω S) := by
    simp [topIdSubProj, hk]
  rw [hsub, map_sub]
  have hsm := congr_arg (fun L => L (ω S))
    (substPrefix_m_comp_leadingProj (p := p) (m := m) (ρ := ρ))
  simp only [ContinuousLinearMap.comp_apply] at hsm
  rw [hsm]; abel

lemma leadingHomotopy_top_comp_proj {k : ℕ} (hk : k + 1 = m) :
    (leadingHomotopy k : KoszulSpace p m ρ (k + 1) →L[ℂ_[p]] _).comp
      (koszulLeadingProj (k + 1)) = 0 := by
  refine ContinuousLinearMap.ext fun ω => funext fun S => ?_
  change leadingHomotopyRaw k (topIdSubProj (k + 1) (koszulLeadingProj (k + 1) ω)) S = 0
  have h0 : topIdSubProj (k + 1) (koszulLeadingProj (k + 1) ω) = 0 := funext fun T => by
    have hpp := congr_arg (fun L => L (ω T)) leadingProj_comp_leadingProj
    simp only [ContinuousLinearMap.comp_apply] at hpp
    simp [topIdSubProj, hk, koszulLeadingProj, hpp]
  rw [h0, map_zero]; rfl

end LeadingKoszul

end Dwork
